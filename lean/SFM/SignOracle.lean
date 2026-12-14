module

public import SFM.Centerpoint

/-!
# Computing the canonical sign base with a finite query plan

Each prefix needs the minimum over its subsets and the minimum over its
supersets. Run the cubic centerpoint plan on each projected table and
query the attaining address. The plan returns a finite table of addresses.
Their observed values give every price by an integer linear form. All
branch decisions use signs of integer linear forms on observed entries.
-/

@[expose] public section
namespace SFM.SignOracle
open Finset Transfer SignBase

noncomputable section

section Trace
variable {Q A Y B : Type} {d : ℕ}

/-- Execute a plan and retain its complete query history, most recent first. -/
def finish (obs : B → List Q → A) (s : B) (H : List Q) :
    {d : ℕ} → Plan Q A Y d → List Q × Y
  | _, .output y => (H, y)
  | _, .query q k => finish obs s (q :: H) (k (obs s (q :: H)))

theorem finish_run (obs : B → List Q → A) (s : B) (H : List Q) (t : Plan Q A Y d) :
    (finish obs s H t).2 = run obs s H t := by
  induction t generalizing H with
  | output => rfl
  | query q k ih => exact ih _ _

theorem finish_length (obs : B → List Q → A) (s : B) (H : List Q) (t : Plan Q A Y d) :
    (finish obs s H t).1.length ≤ H.length + d := by
  induction t generalizing H with
  | output => exact Nat.le_add_right _ _
  | @query d q k ih =>
    have h := ih (obs s (q :: H)) (q :: H)
    rw [List.length_cons, show H.length + 1 + d = H.length + (d + 1) by omega] at h
    exact h

/-- Increasing the depth allowance does not require dummy queries. -/
private theorem extend_depth (obs : B → List Q → A) (p : Plan Q A Y d) (m : ℕ) :
    ∃ t : Plan Q A Y (d + m), ∀ s H, finish obs s H t = finish obs s H p := by
  induction p with
  | output y => exact ⟨.output y, fun _ _ => rfl⟩
  | @query d q k ih =>
    rw [Nat.succ_add]
    exact ⟨.query q (fun a => (ih a).choose),
      fun s H => (ih (obs s (q :: H))).choose_spec s (q :: H)⟩

end Trace

variable {α : Type} [Fintype α] [DecidableEq α]

/-! ## Signs under a change of query addresses -/

abbrev Projection (α : Type) := Finset α → Finset α

/-- Index the reply by the address map and the set of virtual queries. -/
abbrev Reply (α : Type) [Fintype α] := Projection α → Centerpoint.Code α

abbrev Code (α : Type) [Fintype α] := Finset (Finset α) → Reply α

abbrev Tree (α Y : Type) [Fintype α] := Plan (Finset α) (Reply α) Y

theorem finite_code (α : Type) [Fintype α] : Finite (Code α) := by
  have : Finite (Reply α) := inferInstance
  infer_instance

def tag (h : Finset α → ℝ) : Code α :=
  fun H φ => Centerpoint.tag (Centerpoint.visible H h ∘ φ)

def observe (s : Code α) (H : List (Finset α)) : Reply α := s H.toFinset

/-- Coefficients that map to the same actual address are added. -/
def testCoeff (φ : Projection α) (K : Finset (Finset α)) (b : Centerpoint.Test α)
    (S : Finset α) : ℤ :=
  ∑ T ∈ K, if φ T = S then Centerpoint.coeff b T else 0

theorem observe_iff (h : Finset α → ℝ) (H : List (Finset α)) (φ : Projection α)
    (K : Finset (Finset α)) (b : Centerpoint.Test α) :
    observe (tag h) H φ K b = true ↔
      (∑ S ∈ H.toFinset, (testCoeff φ K b S : ℝ) * h S) < 0 := by
  have he := Centerpoint.observe_iff K.toList (Centerpoint.visible H.toFinset h ∘ φ) b
  rw [Centerpoint.observe, toList_toFinset] at he
  refine he.trans ?_
  suffices heq : (∑ S ∈ H.toFinset, (testCoeff φ K b S : ℝ) * h S) =
      ∑ T ∈ K, (Centerpoint.coeff b T : ℝ) * Centerpoint.visible H.toFinset h (φ T) by
    rw [heq]
    rfl
  simp only [testCoeff, Int.cast_sum, Int.cast_ite, Int.cast_zero, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun T _ => ?_
  rw [sum_ite_eq]
  simp only [Centerpoint.visible, mul_ite, mul_zero]

theorem virtual_reply (h : Finset α → ℝ) (φ : Projection α)
    (K H : List (Finset α)) (hk : ∀ T ∈ K, φ T ∈ H) :
    observe (tag h) H φ K.toFinset = Centerpoint.observe (Centerpoint.tag (h ∘ φ)) K := by
  apply Centerpoint.observe_congr K
  intro T ht
  simp only [Function.comp_apply, Centerpoint.visible, List.mem_toFinset, ite_eq_left (hk T ht)]

/-- Run a virtual plan using the reindexed oracle. Query the returned witness once
more, then continue with its actual address. The extra query makes the observed
value available even if the virtual plan did not itself query its output. -/
theorem compile {Y : Type} {d m : ℕ} (φ : Projection α)
    (K : List (Finset α)) (p : Centerpoint.Tree α d) (k : Finset α → Tree α Y m) :
    ∃ t : Tree α Y (m + d + 1), ∀ (h : Finset α → ℝ) (H : List (Finset α)),
      (∀ T ∈ K, φ T ∈ H) →
      let S := φ (run Centerpoint.observe (Centerpoint.tag (h ∘ φ)) K p)
      ∃ I : List (Finset α), (∀ T ∈ H, T ∈ I) ∧ S ∈ I ∧
        finish observe (tag h) H t = finish observe (tag h) I (k S) := by
  induction p generalizing K with
  | @output d X =>
    obtain ⟨t, ht⟩ := extend_depth observe (k (φ X)) d
    refine ⟨.query (φ X) (fun _ => t), fun h H _ => ?_⟩
    exact ⟨φ X :: H, fun _ hm => List.mem_cons_of_mem _ hm,
      List.mem_cons_self, ht (tag h) (φ X :: H)⟩
  | @query d X next ih =>
    let branch := fun a => (ih a (X :: K)).choose
    refine ⟨.query (φ X) (fun a => branch (a φ (X :: K).toFinset)), fun h H hk => ?_⟩
    have hk' : ∀ T ∈ X :: K, φ T ∈ φ X :: H := by
      intro T hT
      rcases List.mem_cons.mp hT with rfl | hmem
      · exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (hk T hmem)
    let a := Centerpoint.observe (Centerpoint.tag (h ∘ φ)) (X :: K)
    obtain ⟨I, hI, hS, ht⟩ := (ih a (X :: K)).choose_spec h (φ X :: H) hk'
    refine ⟨I, fun T hm => hI T (List.mem_cons_of_mem _ hm), hS, ?_⟩
    rw [finish, virtual_reply h φ (X :: K) (φ X :: H) hk']
    exact ht

/-! ## Constrained minimum values -/

/-- A true flag requires the prefix, a false flag forbids its complement. -/
abbrev Task (α : Type) := Bool × Finset α

abbrev Witnesses (α : Type) := Task α → Finset α

def project : Task α → Projection α
  | (true, P), S => P ∪ S
  | (false, P), S => P ∩ S

def target (h : Finset α → ℝ) : Task α → ℝ
  | (true, P) => upper h P
  | (false, P) => lower h P

omit [Fintype α] in
theorem project_submodular {h : Finset α → ℝ} (hh : IsSubmodular h) (q : Task α) :
    IsSubmodular (h ∘ project q) := by
  intro A B
  rcases q with ⟨flag, P⟩
  cases flag
  · simp only [Function.comp_apply, project]
    rw [inter_union_distrib_left, inter_inter_distrib_left]
    exact hh _ _
  · simp only [Function.comp_apply, project]
    rw [union_union_distrib_left, union_inter_distrib_left]
    exact hh _ _

theorem projected_minimum {h : Finset α → ℝ} (q : Task α) {X : Finset α}
    (hx : IsMinimizer (h ∘ project q) X) : h (project q X) = target h q := by
  rcases q with ⟨flag, P⟩
  cases flag
  · change h (P ∩ X) = lower h P
    refine le_antisymm ?_ (lower_le h inter_subset_left)
    obtain ⟨T, ht, he⟩ := exists_lower h P
    rw [he]
    simpa only [Function.comp_apply, project, inter_eq_right.mpr ht] using hx T
  · exact (minValue_eq hx).symm

/-- The stored address was queried and its actual value is the required minimum. -/
def Recorded (h : Finset α → ℝ) (H : List (Finset α)) (W : Witnesses α) (q : Task α) : Prop :=
  W q ∈ H ∧ h (W q) = target h q

/-- Solve a list of tasks with a fixed centerpoint plan. Preexisting correct
entries remain correct, even for repeated tasks or overlapping actual addresses. -/
theorem record_tasks {d : ℕ} (p : Centerpoint.Tree α d)
    (hp : ∀ h, IsSubmodular h →
      IsMinimizer h (run Centerpoint.observe (Centerpoint.tag h) [] p))
    (L : List (Task α)) (W : Witnesses α) :
    ∃ t : Tree α (Witnesses α) ((d + 1) * L.length),
      ∀ (h : Finset α → ℝ) (H : List (Finset α)), IsSubmodular h →
        let R := finish observe (tag h) H t
        ∀ q, q ∈ L ∨ Recorded h H W q → Recorded h R.1 R.2 q := by
  induction L generalizing W with
  | nil =>
    exact ⟨.output W, fun _ _ _ _ hq => hq.resolve_left (List.not_mem_nil)⟩
  | cons u L ih =>
    let k := fun S => (ih (Function.update W u S)).choose
    obtain ⟨t, ht⟩ := compile (project u) [] p k
    rw [List.length_cons, Nat.mul_succ, ← Nat.add_assoc]
    refine ⟨t, fun h H hh => ?_⟩
    let X := run Centerpoint.observe (Centerpoint.tag (h ∘ project u)) [] p
    let S := project u X
    obtain ⟨I, hI, hS, hr⟩ := ht h H (by simp)
    have hs : h S = target h u := projected_minimum u (hp _ (project_submodular hh u))
    rw [hr]
    dsimp only
    intro q hq
    apply (ih (Function.update W u S)).choose_spec h I hh q
    by_cases hqu : q = u
    · subst q
      right
      simp only [Recorded, Function.update_self]
      exact ⟨hS, hs⟩
    rcases hq with hq | hq
    · exact .inl ((List.mem_cons.mp hq).resolve_left hqu)
    right
    rw [Recorded, Function.update_of_ne hqu]
    exact ⟨hI _ hq.1, hq.2⟩

/-! ## Recovering the prices -/

def tasks (r : Centerpoint.Ranking α) : List (Task α) :=
  (∅ :: Centerpoint.chain r).map (Prod.mk true) ++
    (∅ :: Centerpoint.chain r).map (Prod.mk false)

@[simp] theorem length_tasks (r : Centerpoint.Ranking α) :
    (tasks r).length = 2 * (Fintype.card α + 1) := by
  simp [tasks, two_mul]
  omega

theorem mem_tasks (r : Centerpoint.Ranking α) {P : Finset α}
    (hP : Posterior.IsPrefix r.toEmbedding P) (flag : Bool) : (flag, P) ∈ tasks r := by
  have hm := (Centerpoint.mem_chain_iff r P).mpr hP
  cases flag
  · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨P, hm, rfl⟩))
  · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨P, hm, rfl⟩))

def Complete (r : Centerpoint.Ranking α) (h : Finset α → ℝ)
    (H : List (Finset α)) (W : Witnesses α) : Prop :=
  ∀ P, Posterior.IsPrefix r.toEmbedding P → ∀ flag, Recorded h H W (flag, P)

def budget (n : ℕ) : ℕ := 2 * (n + 1) * ((n + 1) * (n ^ 2 + 1) + 1)

def queried {d : ℕ} (h : Finset α → ℝ) (t : Tree α (Witnesses α) d) : List (Finset α) :=
  (finish observe (tag h) [] t).1

def answer {d : ℕ} (h : Finset α → ℝ) (t : Tree α (Witnesses α) d) : Witnesses α :=
  run observe (tag h) [] t

theorem queried_length {d : ℕ} (h : Finset α → ℝ) (t : Tree α (Witnesses α) d) :
    (queried h t).length ≤ d := by
  simpa only [queried, List.length_nil, zero_add] using finish_length observe (tag h) [] t

/-- Two constrained minima at every prefix, including both endpoints. No separate
global minimization is required. -/
theorem sample_plan (r : Centerpoint.Ranking α) :
    ∃ t : Tree α (Witnesses α) (budget (Fintype.card α)),
      ∀ h, IsSubmodular h → Complete r h (queried h t) (answer h t) := by
  obtain ⟨p, hp⟩ := Centerpoint.cubic_plan α
  obtain ⟨t, ht⟩ := record_tasks p hp (tasks r) (fun _ => ∅)
  have hb : ((Fintype.card α + 1) * (Fintype.card α ^ 2 + 1) + 1) * (tasks r).length =
      budget (Fintype.card α) := by rw [length_tasks, budget, mul_comm]
  rw [← hb]
  refine ⟨t, fun h hh P hP flag => ?_⟩
  unfold queried answer
  rw [← finish_run]
  exact ht h [] hh _ (.inl (mem_tasks r hP flag))

def prefixCoeff (W : Witnesses α) (P T : Finset α) : ℤ :=
  Centerpoint.unitCoeff (W (true, P)) T + Centerpoint.unitCoeff (W (false, P)) T

/-- At most four attaining addresses enter a price. The constant `-minValue h`
in the envelope cancels in consecutive differences. -/
def priceCoeff (r : Centerpoint.Ranking α) (W : Witnesses α) (i : α) (T : Finset α) : ℤ :=
  let P := univ.filter fun j => r.toEmbedding j < r.toEmbedding i
  prefixCoeff W (insert i P) T - prefixCoeff W P T

def evaluate (r : Centerpoint.Ranking α) (W : Witnesses α) (H : List (Finset α))
    (h : Finset α → ℝ) (i : α) : ℝ :=
  ∑ T ∈ H.toFinset, (priceCoeff r W i T : ℝ) * h T

variable {r : Centerpoint.Ranking α} {h : Finset α → ℝ}
  {H : List (Finset α)} {W : Witnesses α}

theorem Complete.support (hc : Complete r h H W) (i : α) (T : Finset α)
    (hne : priceCoeff r W i T ≠ 0) : T ∈ H := by
  by_contra hT
  have hz (P) (hP : Posterior.IsPrefix r.toEmbedding P) : prefixCoeff W P T = 0 := by
    have hn (flag : Bool) : W (flag, P) ≠ T := fun e => hT (e ▸ (hc P hP flag).1)
    simp only [prefixCoeff, Centerpoint.unitCoeff, ite_eq_right (hn true), ite_eq_right (hn false),
      zero_add]
  obtain ⟨ha, hb⟩ := Posterior.marginal_prefixes r.toEmbedding i
  exact hne (by simp only [priceCoeff, hz _ hb, hz _ ha, sub_zero])

theorem Complete.evaluate_eq (hc : Complete r h H W) :
    evaluate r W H h = canonical r.toEmbedding h := by
  have hu (S : Finset α) (hs : S ∈ H) :
      ∑ T ∈ H.toFinset, (Centerpoint.unitCoeff S T : ℝ) * h T = h S := by
    simp only [Centerpoint.unitCoeff, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul,
      zero_mul, sum_ite_eq, List.mem_toFinset, ite_eq_left hs]
  have hp (P) (hP : Posterior.IsPrefix r.toEmbedding P) :
      ∑ T ∈ H.toFinset, (prefixCoeff W P T : ℝ) * h T = upper h P + lower h P := by
    have ht := hc P hP true
    have hf := hc P hP false
    simp only [prefixCoeff, Int.cast_add, add_mul, sum_add_distrib,
      hu _ ht.1, hu _ hf.1, ht.2, hf.2, target]
  funext i
  obtain ⟨ha, hb⟩ := Posterior.marginal_prefixes r.toEmbedding i
  simp only [evaluate, priceCoeff, Int.cast_sub, sub_mul, sum_sub_distrib, hp _ ha, hp _ hb,
    canonical, greedyOn, envelope]
  ring

theorem budget_le (n : ℕ) : budget n ≤ 4 * (n + 1) ^ 4 := by
  calc
    _ ≤ budget n + (2 * n ^ 4 + 12 * n ^ 3 + 20 * n ^ 2 + 10 * n) := Nat.le_add_right _ _
    _ = _ := by unfold budget; ring

/-- Decode the returned symbolic vector from the actual queried entries. -/
def prices {d : ℕ} (r : Centerpoint.Ranking α) (t : Tree α (Witnesses α) d)
    (h : Finset α → ℝ) : α → ℝ :=
  evaluate r (answer h t) (queried h t) h

/-- A single finite plan for a prescribed internal order. The depth and the
transcript length bound hold on arbitrary inputs. On submodular inputs the
returned coefficients use only recorded addresses and recover the canonical
prices exactly. Normalization gives base feasibility and the two sign masses.
The comparative statics concern two runs of the same plan. -/
theorem quartic_sign_base (r : Centerpoint.Ranking α) :
    ∃ t : Tree α (Witnesses α) (budget (Fintype.card α)),
      (∀ h, (queried h t).length ≤ budget (Fintype.card α)) ∧
      (∀ h, IsSubmodular h →
        (∀ i T, priceCoeff r (answer h t) i T ≠ 0 → T ∈ queried h t) ∧
        prices r t h = canonical r.toEmbedding h ∧
        (h ∅ = 0 → IsBase h (prices r t h) ∧
          (∑ i, max (-(prices r t h i)) 0) = -minValue h ∧
          (∑ i, max (prices r t h i) 0) = h univ - minValue h)) ∧
      ∀ h h', IsSubmodular h → IsSubmodular h' → Monotone (fun S => h' S - h S) →
        ∀ i, prices r t h i ≤ prices r t h' i := by
  obtain ⟨t, ht⟩ := sample_plan r
  have he (h) (hh : IsSubmodular h) : prices r t h = canonical r.toEmbedding h :=
    (ht h hh).evaluate_eq
  refine ⟨t, fun h => queried_length h t, ?_, ?_⟩
  · intro h hh
    refine ⟨(ht h hh).support, he h hh, fun h0 => ?_⟩
    rw [he h hh]
    exact ⟨isBase_canonical _ hh h0, negative_mass _ hh h0, positive_mass _ hh⟩
  · intro h h' hh hh' hd i
    rw [he h hh, he h' hh']
    exact canonical_mono _ hh hd i

end
end SFM.SignOracle
