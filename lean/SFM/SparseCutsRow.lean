module
public import SFM.SparseCutsExterior
public import SFM.SparseCanonProgram
public import SFM.BaseFieldExteriorCoarseCanon

/-!
# The sparse row's supported positions and exterior grid

Outside the support the angular coordinate is R/4. The negative
mask is strict and the positive one is weak, so both receive their
own appropriately translated cut.
-/

@[expose] public section
namespace SFM.Sparse.Parity.Plan
open Finset BaseField Board Repair BaseField.Slots Folds Widths
open scoped Classical
noncomputable section

variable {ι Y Z V : Type} [Fintype ι] [DecidableEq ι] [Fintype Y] [Fintype Z] 
  [DecidableEq V] {K M b : ℕ} {q : ι → ℝ} {R : ℕ → ℝ} {h : ℕ → ℕ}
  {U : Finset ι} {φ : ℕ → ι → ℝ} {ζ ε : ℝ}
  (P : Plan q φ K M h R ζ U ε b) (i : Families K) (w : Rows M)
  {s : Budget.Scale} {n m N : ℕ} {D : ι → ι → ℝ} {a δ u C : ℝ}
  {y : Y → ι → ℝ} {z : Z → ι → ℝ} {A : ι → Finset V} {L : List ι}
  (B : Prepared s n m N a δ u (R i.1) C D q y z)
  (H : Reference n A q L) (x : P.Ticket i w) (j k : Fin m)

def supported (U : Finset ι) (l : List ι) : Finset (Fin l.length) :=
  univ.filter fun i => l.get i ∈ U

omit [Fintype ι] in
theorem supported_card (U : Finset ι) (l : List ι) (hn : l.Nodup) :
    (supported U l).card ≤ U.card := by
  let e : Fin l.length ↪ ι := ⟨l.get,List.nodup_iff_injective_get.mp hn⟩
  rw [← card_map (f:=e)]
  apply card_le_card
  intro a ha
  obtain ⟨b,hb,rfl⟩ := mem_map.mp ha
  exact (mem_filter.mp hb).2

local notation "O" => P.ordinal i w B H x j k
local notation "u₀" => List.get (Plan.strips P i w) x

def rowCuts :=
  Cuts.all (O).q N (midpoint a δ u) u (midpoint a δ u - first a δ j)
    ((u₀).1 + R i.1 / 4) ((u₀).2 - R i.1 / 4)

omit [DecidableEq ι] [Fintype Y] [Fintype Z] [DecidableEq V] in
theorem rowCuts_card {t : ℕ} (ht : R i.1 = (t:ℝ) * u) :
    (P.rowCuts i w B H x j k).card ≤ 3*(2*t+1)+2 :=
  Cuts.cardinal _ _ _ _ _ (O).span B.setup.fresh.positive ht

omit [DecidableEq ι] [Fintype Y] [Fintype Z] [DecidableEq V] in
theorem rowCuts_mono :
    ∀ c ∈ P.rowCuts i w B H x j k, ∀ l m, (O).q m ≤ (O).q l → c m → c l :=
  Cuts.increasing

omit [Fintype Y] [Fintype Z] [DecidableEq V] in
theorem left_off (r : Fin (Parity.selected (R i.1) i.2 w q L).length)
    (hr : r ∉ supported U (Parity.selected (R i.1) i.2 w q L)) :
    r ∈ (O).F ↔ (u₀).1 + R i.1 / 4 < (O).q r := by
  let v := Port.windowEquiv (R i.1) (number i.2 w) q L H.all H.nodup r
  have h0 : v.val ∉ U := fun h => hr (mem_filter.mpr ⟨mem_univ _,h⟩)
  have he : r ∈ (O).F ↔ v ∈ P.negativeMask i w x :=
    mem_filter.trans (and_iff_right (mem_univ _))
  rw [he,negativeMask]
  simp only [Folds.mem_above,Pi.sub_apply,Function.comp_apply]
  change (u₀).1 < q v.val - φ i.1 v.val ↔ _ < q v.val
  rw [P.deck.fixed _ i.1.isLt _ h0,lt_sub_iff_add_lt]

omit [Fintype Y] [Fintype Z] [DecidableEq V] in
theorem right_off (r : Fin (Parity.selected (R i.1) i.2 w q L).length)
    (hr : r ∉ supported U (Parity.selected (R i.1) i.2 w q L)) :
    r ∈ (O).G ↔ (u₀).2 - R i.1 / 4 ≤ (O).q r := by
  let v := Port.windowEquiv (R i.1) (number i.2 w) q L H.all H.nodup r
  have h0 : v.val ∉ U := fun h => hr (mem_filter.mpr ⟨mem_univ _,h⟩)
  have he : r ∈ (O).G ↔ v ∈ P.positiveMask i w x :=
    mem_filter.trans (and_iff_right (mem_univ _))
  rw [he,positiveMask]
  simp only [mem_upperSet,Pi.add_apply,Function.comp_apply]
  change (u₀).2 ≤ q v.val + φ i.1 v.val ↔ _ ≤ q v.val
  rw [P.deck.fixed _ i.1.isLt _ h0,sub_le_iff_le_add]

end
end SFM.Sparse.Parity.Plan
