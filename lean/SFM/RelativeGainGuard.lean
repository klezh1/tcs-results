module
public import SFM.RelativeGainGuardMachine

/-!
# A measured deterministic plan with one terminal row check

The observer uses only query replies, starting from the already public
reply. The terminal predicate may also refer to hidden data. The host
receives the actual history and answer together with the success bit.
-/

@[expose] public section
namespace SFM.RelativeGain.Guard
open Finset Prior InformationCost Movement
open scoped Classical
noncomputable section

abbrev Continue (ι Q R B Z σ : Type) :=
  List (Letter R B) → List Q → (ι → ℝ) → Z → R → Bool → σ

variable {Ω Code Q A R Y Z ι σ : Type} {S : List Q → Type}
    (P : Kernels.Problem Ω Code Q A R Y S) (x : ι → Ω)
    (B : Type) [Fintype B] (y : Y) (bad : Alarm ι Q R Z)
    {d : ℕ} (p : Transfer.Plan Q R Z d) (r : R) (backup : σ)
    (next : Continue ι Q R B Z σ)

/-- The event for the deterministic oracle, before introducing a word. -/
def alarm (h : List Q) (i : ι) : Prop :=
  let z := SignOracle.finish (PolicyTrace.reply P) (x i) h p
  bad i z.1 (PolicyTrace.reply P (x i) z.1) z.2

def close (l : List (Letter R B)) (v : State ι Q (Task Q R Z)) : σ :=
  match v.data with
  | .done z a b => next l v.paid v.weight z a b
  | .running .. => backup

variable (S) in
def batch : Plan ι Q R Y B σ (Task Q R Z) S :=
  ⟨d, machine B S y bad, .running p r, close B backup next⟩

variable (S) in
def stage : Plan ι Q R Y B σ (List (Letter R B)) S :=
  (batch S B y bad p r backup next).universal

variable (S) in
@[simp] theorem length : (stage S B y bad p r backup next).length = d+1 := rfl

variable [Fintype ι] (u : State ι Q σ) (hu : u.positive)
    (hr : ∀ i, 0 < u.weight i → r = PolicyTrace.reply P (x i) u.paid)

include hu hr

theorem completed (l : List (Letter R B)) (hl : l.length = d+1)
    {i : ι} (hi : 0 < ((stage S B y bad p r backup next).finish P x u l).weight i) :
    let t := stage S B y bad p r backup next
    let z := SignOracle.finish (PolicyTrace.reply P) (x i) u.paid p
    let v := t.finish P x u l
    0 < u.weight i ∧ v.paid = z.1 ∧
      v.data = next l v.paid v.weight z.2 (PolicyTrace.reply P (x i) z.1)
        (decide (¬ alarm P x bad p u.paid i)) ∧
      (t.passes u l ↔ ¬ alarm P x bad p u.paid i) ∧ t.calls u l ≤ d := by
  simp only [stage, Plan.universal_finish, Plan.universal_passes, Plan.universal_calls] at hi ⊢
  let M := machine B S y bad
  change 0 < u.weight i * M.likelihood P x (.running p r) u.paid i l at hi
  have h₁ := pos_of_mul_pos_left hi (M.likelihood_nonneg _ _ _ _ _ _)
  have h₂ := pos_of_mul_pos_right hi (hu.1 i)
  rw [hr i h₁] at h₂ ⊢
  obtain ⟨hf,hk,hc⟩ := path P x B y bad p i u.paid l hl.ge h₂
  refine ⟨h₁, congrArg Prod.snd hf, ?_, hk, hc⟩
  let a := batch S B y bad p (PolicyTrace.reply P (x i) u.paid) backup next
  let v := a.last P x u l
  let z := SignOracle.finish (PolicyTrace.reply P) (x i) u.paid p
  have he : v.data = .done z.2 (PolicyTrace.reply P (x i) z.1)
      (decide (¬ alarm P x bad p u.paid i)) := congrArg Prod.fst hf
  change close B backup next l v = next l v.paid v.weight _ _ _
  rw [close, he]

theorem accepted (l : List (Letter R B)) (hl : l.length = d+1)
    {i : ι} (hi : 0 < ((stage S B y bad p r backup next).last P x u l).weight i) :
    (stage S B y bad p r backup next).passes u l ↔ ¬ alarm P x bad p u.paid i :=
  (completed P x B y bad p r backup next u hu hr l hl hi).2.2.2.1

theorem bound (l : List (Letter R B)) (hl : l.length = d+1)
    (hp : ((stage S B y bad p r backup next).finish P x u l).positive) :
    (stage S B y bad p r backup next).calls u l ≤ d := by
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero hp.2.ne'
  exact (completed P x B y bad p r backup next u hu hr l hl (i := i)
    ((hp.1 i).lt_of_ne hi.symm)).2.2.2.2

variable [Fintype R]

omit hr in
def rejection {Ω Code Q A R Y ι B σ τ : Type} {S : List Q → Type}
    [Fintype ι] [Fintype R] [Fintype B] (P : Kernels.Problem Ω Code Q A R Y S)
    (x : ι → Ω) (p : Plan ι Q R Y B σ τ S) (u : State ι Q σ) (hu : u.positive) : ℝ :=
  prob (trialLaw P x p.pilot p.localState u.paid (u.rows hu) p.length).p
    (fun a => ¬ p.passes u (List.ofFn a.2))

theorem rejection_eq :
    rejection P x (stage S B y bad p r backup next) u hu =
      prob (u.rows hu).p (alarm P x bad p u.paid) := by
  let a := stage S B y bad p r backup next
  let μ := trialLaw P x a.pilot a.localState u.paid (u.rows hu) a.length
  have hm : Projects (u.rows hu) μ Prod.fst := trial_rows _ _ _ _ _ _ _
  refine Eq.trans ?_ (hm.probability (alarm P x bad p u.paid))
  unfold rejection prob
  refine sum_congr rfl fun w _ => ?_
  change μ.p w * _ = μ.p w * _
  rcases (μ.nonneg w).eq_or_lt with hw | hw
  · rw [← hw, zero_mul, zero_mul]
  have hi : 0 < (a.last P x u (List.ofFn w.2)).weight w.1 := by
    have hp := (u.support hu _).mp (hm.positive hw)
    have ha := pos_of_mul_pos_right hw ((u.rows hu).nonneg w.1)
    exact mul_pos hp ha
  have hk := accepted P x B y bad p r backup next u hu hr (List.ofFn w.2)
    (by rw [List.length_ofFn]; rfl) hi
  simp only [flag,hk,not_not]

theorem rejection_le_iff (δ : ℝ) :
    rejection P x (stage S B y bad p r backup next) u hu ≤ δ ↔
      prob (u.rows hu).p (alarm P x bad p u.paid) ≤ δ := by
  rw [rejection_eq P x B y bad p r backup next u hu hr]

end
end SFM.RelativeGain.Guard
