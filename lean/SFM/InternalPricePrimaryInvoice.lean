module

public import SFM.InternalPricePrimaryPoolCost
public import SFM.FilterPrimaryPermit
public import SFM.EpochCountsQueries

/-!
# The common primary list and its measured receipts

The pilot and the deterministic score list use the same trial words.
All accepted choices in every changed cell can be repriced on any
extension of the paid histories. The charge is proportional to the
occupied positions in precisely the refreshed cells.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design.Pilots
open Finset CenterUpdate RelativeGain BaseField BaseField.Windows FilterMesh FilterPilot
open Widths FiniteMenu FiniteMenu.Catalogue InformationCost InternalPrice
open scoped Classical
noncomputable section

variable {V Ω σ κ α β : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d A : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] {R : Design H k n d} {P : H.Active α}
  [LinearOrder β] {r : α ↪ β}
  {ν : SlabSlack.Law Ω} {f : Ω → Finset (Fin n) → ℝ}
  {l : List (Finset (Fin n))} {ρ : RestrictionAudit.Labels (Fin n) α}
  {M : Global n} {D : Site ν f M.target l ρ P.layout}
  {U : D.Measurements r (scale P k)}
  (B : R.PrimaryPilots P U) (hA : 0 < A) (i : R.CellSet P U → Fin M.letters)
  (hs : Fintype.card α ≤ n) (changed : R.CellSet P U → Prop)

open RestrictionAudit

structure PrimaryInvoice where
  fixed : List (Addr n)
  fits : Schedule.Fits (B.pool hA i hs changed) M
  steps : ((B.pool hA i hs changed).length:ℝ) ≤ s.p 31999825
  cost : (Schedule.cost (B.pool hA i hs changed) n:ℝ) ≤ s.p 31999840
  bound : (fixed.length:ℝ) ≤ s.p 31999758
  price : (fixed.length:ℝ) + (Schedule.cost (B.pool hA i hs changed) n:ℝ) ≤ s.p 150 * weight changed
  receipt : ∀ a, changed a → ∀ paid, fixed ⊆ paid → B.Receipt hA i hs a paid

variable (h : Large s n) (hm : Fintype.card V ≤ n+2) (hu : (A:ℝ) ≤ s.p 65)
    (hk : ((univ.image H.q).card:ℝ) ≤ 863*s.p 31999680)

include h hm hu

theorem fixed_trial (v : Schedule.Fits (B.pool hA i hs changed) M)
    (a : R.CellSet P U) (j : Fin (Parameters.repeats n)) :
    ∃ reads : List (Addr n), changed a →
      (reads.length:ℝ) ≤ s.p 68 * (occupied a).card ∧
      ∀ m : List (Addr n), reads ⊆ m →
        ∀ τ : Instruction α P.Index → ℝ,
          (∀ J ∈ B.acts hA i hs a j, J.physical P.layout.A (expand ρ) (τ J) ⊆ m) →
            Nonempty ((B.design hA i hs a j).Measured
              (prior P.layout (width a.val.1) a.val.2) (expand ρ) M m τ) := by
  by_cases hc : changed a
  · have hv := v.portion (B.part hA i hs changed hc j)
    obtain ⟨q,hq,hq'⟩ := R.primary_read P a.val.1 (B.x a) hA ((B.trial a).word (i a) j)
      hs (expand ρ) h hm hu hv (List.Sublist.refl _)
    refine ⟨q,fun _ => ⟨(Nat.cast_le.mpr hq).trans ?_,hq'⟩⟩
    rw [B.positions hA i a j]
    exact B.attempt_invoice hA i h hm hu a j
  · exact ⟨[],fun he => (hc he).elim⟩

theorem fixed_reads (v : Schedule.Fits (B.pool hA i hs changed) M) :
    ∃ q : List (Addr n), (q.length:ℝ) ≤ s.p 69 * weight changed ∧
      ∀ a, changed a → ∀ paid, q ⊆ paid → B.Receipt hA i hs a paid := by
  choose r hr using B.fixed_trial hA i hs changed h hm hu v
  refine ⟨(univ.filter changed).toList.flatMap (fun a => univ.toList.flatMap (r a)),?_,?_⟩
  · rw [list_attempts changed r]
    exact sum_attempts changed h _ (fun a ha j => (hr a j ha).1)
  · intro a ha paid hq j _ m hpm τ hd
    apply (hr a j ha).2 m _ τ hd
    intro y hy
    exact hpm (hq (List.mem_flatMap.mpr ⟨a,mem_toList.mpr (mem_filter.mpr ⟨mem_univ _,ha⟩),
      List.mem_flatMap.mpr ⟨j,mem_toList.mpr (mem_univ _),hy⟩⟩))

include hk in
theorem invoice (hM : M.Sized) (hc : Parameters.capacity n ≤ M.bound) :
    Nonempty (B.PrimaryInvoice hA i hs changed) := by
  have v := B.pool_fits hA i hs changed h hm hu hk hM hc
  obtain ⟨q,hq,hr⟩ := B.fixed_reads hA i hs changed h hm hu v
  refine ⟨⟨q,v,B.pool_length hA i hs changed h hm hu hk,
    B.pool_cost hA i hs changed h hm hu hk,?_,?_,hr⟩⟩
  · refine hq.trans ((mul_le_mul_of_nonneg_left (weight_bound changed hk) (s.nn _)).trans ?_)
    rw [s.mul]
    exact s.mono (by decide)
  · refine (add_le_add hq (B.cost_by_weight hA i hs changed h hm hu)).trans ?_
    rw [← add_mul]
    have hn : 0 ≤ weight changed := sum_nonneg fun _ _ => Nat.cast_nonneg _
    refine mul_le_mul_of_nonneg_right ?_ hn
    linarith only [s.mono (show (69:ℤ) ≤ 149 by decide),
      s.step_le (show (149:ℤ) < 150 by decide),s.nn 149]

end
end SFM.LiveProgress.Reset.Design.Pilots
