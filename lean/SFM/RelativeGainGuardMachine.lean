module
public import SFM.RelativeGainUniversal
public import SFM.SignOracle

/-!
# A deterministic sign plan followed by a virtual check

Every query stores the current visible reply. When the plan stops the
machine checks the row-specific predicate exactly once. All remaining
positions, including those after an early return, are filled with
deterministic successful checks.
-/

@[expose] public section
namespace SFM.RelativeGain.Guard
open Prior Kernels Transfer
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y Z ι : Type} {B : Type} [Fintype B] {S : List Q → Type}
    {d : ℕ}

inductive Task (Q R Z : Type) where
  | running {d : ℕ} (p : Transfer.Plan Q R Z d) (reply : R)
  | done (answer : Z) (reply : R) (passed : Bool)

abbrev Alarm (ι Q R Z : Type) := ι → List Q → R → Z → Prop

def machine (B : Type) [Fintype B] (S : List Q → Type) (y : Y)
    (bad : Alarm ι Q R Z) : Machine ι Q R Y B (Task Q R Z) S where
  act
    | .running (.output z) r, h => .check (fun i => decide (¬ bad i h r z))
    | .running (.query q _) _, _ => .ask q
    | .done .., _ => .check (fun _ => true)
  update
    | .running (.output z) r, .inr (.inl b) => .done z r b
    | .running (.query _ k) _, .inl r => .running (k r) r
    | a, _ => a
  answer _ := y

variable (P : Problem Ω Code Q A R Y S) (x : ι → Ω)
    (B : Type) [Fintype B] (y : Y) (bad : Alarm ι Q R Z)

private theorem forced {σ : Type} (M : Machine ι Q R Y B σ S)
    {z : σ} {h : List Q} {i : ι} {e : Letter R B} {l : List (Letter R B)}
    (hp : 0 < M.likelihood P x z h i (e :: l)) :
    0 < (M.act z h).prob P x i e ∧
    0 < M.likelihood P x (M.update z e) (M.act z h).paid i l := by
  rw [Machine.likelihood] at hp
  exact ⟨pos_of_mul_pos_left hp (M.likelihood_nonneg _ _ _ _ _ _),
    pos_of_mul_pos_right hp ((M.act _ _).nonneg _ _ _ _)⟩

private theorem forced_check {h : List Q} {i : ι} {e : Letter R B} (ok : ι → Bool)
    (hp : 0 < (Action.check (h := h) (S := S) ok).prob P x i e) :
    e = .inr (.inl (ok i)) := by
  rcases e with r | b | a
  · simp [Action.prob] at hp
  · rw [Action.prob] at hp
    split at hp
    · next hr => rw [hr]
    · exact (lt_irrefl _ hp).elim
  · simp [Action.prob] at hp

private theorem forced_query {h : List Q} {i : ι} {e : Letter R B} (q : Q)
    (hp : 0 < (Action.ask (h := h) (S := S) q).prob P x i e) :
    e = .inl (PolicyTrace.reply P (x i) (q :: h)) := by
  rcases e with r | b | a
  · rw [Action.prob] at hp
    split at hp
    · next hr => rw [hr]
    · exact (lt_irrefl _ hp).elim
  · simp [Action.prob] at hp
  · simp [Action.prob] at hp

theorem padding (z : Z) (r : R) (b : Bool) (h : List Q) (i : ι) (l : List (Letter R B))
    (hp : 0 < (machine B S y bad).likelihood P x (.done z r b) h i l) :
    let M := machine B S y bad
    M.finish (.done z r b) h l = (.done z r b,h) ∧
      M.passes (.done z r b) h l ∧ M.calls (.done z r b) h l = 0 := by
  induction l with
  | nil => exact ⟨rfl,trivial,rfl⟩
  | cons e l ih =>
    obtain ⟨ha,hb⟩ := forced P x B _ hp
    have he := forced_check P x B (h := h) (i := i) (e := e) (fun _ => true) ha
    subst e
    obtain ⟨hf,hk,hc⟩ := ih hb
    exact ⟨hf, ⟨rfl,hk⟩, (Nat.zero_add _).trans hc⟩

theorem path (p : Transfer.Plan Q R Z d) (i : ι) (h : List Q)
    (l : List (Letter R B)) (hl : d+1 ≤ l.length)
    (hp : 0 < (machine B S y bad).likelihood P x
      (.running p (PolicyTrace.reply P (x i) h)) h i l) :
    let M := machine B S y bad
    let r := PolicyTrace.reply P (x i)
    let z := SignOracle.finish (PolicyTrace.reply P) (x i) h p
    let a := Task.running p (r h)
    M.finish a h l = (.done z.2 (r z.1) (decide (¬ bad i z.1 (r z.1) z.2)),z.1) ∧
      (M.passes a h l ↔ ¬ bad i z.1 (r z.1) z.2) ∧ M.calls a h l ≤ d := by
  induction p generalizing h l with
  | @output d z =>
    cases l with
    | nil => simp at hl
    | cons e l =>
      let r := PolicyTrace.reply P (x i) h
      let ok := fun j => decide (¬ bad j h r z)
      obtain ⟨ha,hb⟩ := forced P x B _ hp
      have he := forced_check P x B (h := h) (i := i) (e := e) ok ha
      subst e
      obtain ⟨hf,hk,hc⟩ := padding P x B y bad z r (ok i) h i l hb
      refine ⟨hf, ?_, ?_⟩
      · change (ok i = true ∧ _) ↔ ¬ bad i h r z
        exact ⟨fun j => of_decide_eq_true j.1,fun j => ⟨decide_eq_true j,hk⟩⟩
      · exact ((Nat.zero_add _).trans hc).trans_le (Nat.zero_le _)
  | @query d q k ih =>
    cases l with
    | nil => simp at hl
    | cons e l =>
      obtain ⟨ha,hb⟩ := forced P x B _ hp
      have he := forced_query P x B (h := h) (i := i) (e := e) q ha
      subst e
      let r := PolicyTrace.reply P (x i) (q :: h)
      obtain ⟨hf,hk,hc⟩ := ih r (q :: h) l (Nat.le_of_succ_le_succ hl) hb
      exact ⟨hf, ⟨fun h => hk.mp h.2,fun h => ⟨rfl,hk.mpr h⟩⟩,
        (Nat.add_comm 1 _).trans_le (Nat.add_le_add_right hc 1)⟩

end
end SFM.RelativeGain.Guard
