module

public import SFM.MeasuredSampleGuard
public import SFM.BucketTrials

/-!
# Physical path guarantees

Exact payoff identities transfer properties to the positive support of a
policy. With deterministic endpoints redirected using the guard signs,
the same properties hold for all signal outcomes at the actual table.
-/

@[expose] public section
namespace SFM.MeasuredSample

open Finset Kernels PolicyTrace FiniteMenu.Simulation
open scoped Classical
noncomputable section

section Paths

variable {Q I J Y : Type} [Fintype Q] {h : List Q} {q b : ℕ}
    (M : Menu Q I J) (x : Q → ℝ)

/-- All bit strings, using the actual sign response at each query. -/
def EveryLeaf (T : Y → Prop) : {h : List Q} → {q b : ℕ} → Tree M Y h q b → Prop
  | _, _, _, .output y => T y
  | l, _, _, .query a k => EveryLeaf T (k (M.restrictSigns (a :: l) (M.signs x)))
  | _, _, _, .signal _ k => ∀ u, EveryLeaf T (k u)

theorem EveryLeaf.follows {M : Menu Q I J} {legal : (Q → ℝ) → Prop}
    {x : {x // legal x}} {valid : (Q → ℝ) → Y → Prop}
    {p : Tree M Y h q b} {z : Trace Q (Menu.Signs I) Y M.Label} {T : Y → Prop}
    (he : EveryLeaf M x.val T p) (hz : Follows (experiment M legal valid) x p z) :
    T z.answer := by
  induction hz with
  | output y => rw [EveryLeaf] at he; exact he
  | query _ _ _ ih => rw [EveryLeaf] at he; exact ih he
  | signal _ _ _ _ ih => rw [EveryLeaf] at he; exact ih (he _)

theorem payoff_nonneg {g : Y → ℝ} (hg : ∀ y, 0 ≤ g y) (p : Tree M Y h q b) :
    0 ≤ payoff M x g p := by
  induction p with
  | output y => exact hg _
  | query _ _ ih => exact ih _
  | signal s _ ih =>
    have hp := (M.ratio s.val).prob_bounds x
    exact add_nonneg (mul_nonneg hp.1 (ih _)) (mul_nonneg (sub_nonneg.mpr hp.2) (ih _))

private theorem branch_zero {p : ℝ} {g : Bool → ℝ} (hp : 0 ≤ p ∧ p ≤ 1)
    (hg : ∀ u, 0 ≤ g u) (he : mix p g = 0) {u : Bool} (hu : 0 < branch p u) : g u = 0 := by
  unfold mix at he
  cases u
  · have hn := mul_nonneg hp.1 (hg true)
    have hz : (1-p) * g false = 0 := by
      have := mul_nonneg (sub_nonneg.mpr hp.2) (hg false)
      linarith only [he, hn, this]
    exact (mul_eq_zero.mp hz).resolve_left (ne_of_gt hu)
  · have hn := mul_nonneg (sub_nonneg.mpr hp.2) (hg false)
    have hz : p * g true = 0 := by
      have := mul_nonneg hp.1 (hg true)
      linarith only [he, hn, this]
    exact (mul_eq_zero.mp hz).resolve_left (ne_of_gt hu)

/-- The stronger property is proved without assuming that a zero-weight
outcome of a bit is physically impossible. -/
theorem Guard.all {F G : Finset (Form Q)} (hG : Guard.forms F ⊆ G)
    {g : Y → ℝ} (hg : ∀ y, 0 ≤ g y) {T : Y → Prop} (ht : ∀ y, g y = 0 → T y)
    (p : Tree (FiniteMenu.menu F) Y h q b) (hp : payoff (FiniteMenu.menu F) x g p = 0) :
    EveryLeaf (FiniteMenu.menu G) x T (Guard.repair hG p (FiniteMenu.observe G x h)) := by
  induction p with
  | output y =>
    rw [Guard.repair, EveryLeaf]
    exact ht y hp
  | query a k ih =>
    rw [Guard.repair, EveryLeaf, (Guard.sim hG).decode_eq]
    exact ih _ hp
  | signal s k ih =>
    rw [Guard.repair, EveryLeaf]
    rw [payoff] at hp
    intro u
    apply ih
    exact branch_zero (((FiniteMenu.menu F).ratio s.val).prob_bounds x) (fun w => payoff_nonneg _ _ hg (k w))
      hp ((Guard.bit_spec hG s x).1 u)

end Paths

variable {α β : Type} [Fintype α] [DecidableEq α]
    {h : History α} {q b : ℕ} {D : Decoder α β} {G : Forms α}
    {s : Table α → SampleGrid.Program α β}

/-- A single strategy, independent of the input, realizing both the law
and all the pathwise postconditions of the specified real-reply program. -/
def Realizes (D : Decoder α β) (s : Table α → SampleGrid.Program α β)
    (p : Strategy G D h q b) : Prop :=
  (∀ r, Safe D.paid (p r)) ∧
    ∀ f, IsSubmodular f →
    (∀ g, payoff (FiniteMenu.menu G) f (fun c => g (D.eval f c))
      (p (FiniteMenu.observe G f h)) = SampleGrid.Program.mean f g (s f)) ∧
    ∀ T, Bucket.Every f T (s f) →
      EveryLeaf (FiniteMenu.menu G) f (fun c => T (D.eval f c)) (p (FiniteMenu.observe G f h))

theorem Implements.realizes {E : Forms α}
    (hE : Implements h q b D (fun f g => SampleGrid.Program.mean f g (s f)) E)
    (G : Forms α) (hG : Guard.forms E ⊆ G) (l : History α) (hl : h ⊆ l) :
    ∃ p : Strategy G D l q b, Realizes D s p := by
  obtain ⟨p, hp, he⟩ := hE E (Subset.refl _) l hl
  let u := fun r => Guard.repair hG (p ((Guard.sim hG).decode r)) r
  refine ⟨u, fun _ => Guard.safe hG _ (hp _), fun f hf => ?_⟩
  have hd : (Guard.sim hG).decode (FiniteMenu.observe G f l) = FiniteMenu.observe E f l :=
    (Guard.sim hG).decode_eq _ _
  unfold u
  rw [hd]
  refine ⟨fun g => (Guard.payoff_eq hG _ _ _).trans (he _ hf g), fun T ht => ?_⟩
  let bad := fun y => if T y then (0:ℝ) else 1
  have hn (y) : 0 ≤ bad y := by unfold bad; split <;> simp
  refine Guard.all f hG (g := fun c => bad (D.eval f c)) (fun c => hn _) ?_ _ ?_
  · intro y hy
    by_contra h
    simp [bad, h] at hy
  · rw [he f hf bad]
    apply le_antisymm _ (SampleGrid.Program.mean_nonneg f hn _)
    rw [← Bucket.mean_zero f (s f)]
    exact Bucket.mean_on_every ht (fun _ h => le_of_eq (ite_eq_left h))

theorem Compiles.realizes (hs : Compiles h q D (fun f g => SampleGrid.Program.mean f g (s f))) :
    ∃ (F : Forms α) (b : ℕ), ∀ G : Forms α, F ⊆ G → ∀ l, h ⊆ l →
      ∃ p : Strategy G D l q b, Realizes D s p := by
  obtain ⟨E, b, hE⟩ := hs
  exact ⟨Guard.forms E, b, hE.realizes⟩

end
end SFM.MeasuredSample
