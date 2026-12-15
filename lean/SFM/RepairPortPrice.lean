module

public import SFM.RepairPortWire
public import SFM.FilterPilotWindow

/-!
# The physical scan coordinate of an unchanged window

Source order matters to a tied greedy scan. A common local list gives
exact equality of every price coordinate, including when the names of
the atoms or the normalization constant have changed.
-/

@[expose] public section
namespace SFM.Repair.Port
open Finset BaseField Interleave PriceTransport.Pass
open scoped Classical
noncomputable section

theorem corresponding_price {B α ι γ α' ι' γ' : Type}
    [DecidableEq B] [DecidableEq α] [DecidableEq γ] [DecidableEq α'] [DecidableEq γ']
    (L : Port B α ι) (L' : Port B α' ι') (u : List B)
    (π : ι → γ) (π' : ι' → γ') (i : γ) (i' : γ')
    {f : Finset α → ℝ} {f' : Finset α' → ℝ}
    (hf : ∀ U, f (L.side U) - f (L.side ∅) = f' (L'.side U) - f' (L'.side ∅))
    (he : ∀ k, i = π (L.e k) ↔ i' = π' (L'.e k)) :
    coordinate L.atom L.pre π f (u.map L.e) i =
    coordinate L'.atom L'.pre π' f' (u.map L'.e) i' := by
  rw [coordinate,coordinate,← L.side_empty,← L'.side_empty,L.scan_map,L'.scan_map]
  apply congrArg (fun F => scan atOne F ∅ u)
  funext U k
  have hv := congrArg₂ (· - ·) (hf (U ∪ {k})) (hf U)
  simp only [side_union,block_one,sub_sub_sub_cancel_right] at hv
  simp only [Interleave.price,hv,he]

end
end SFM.Repair.Port

namespace SFM.LiveProgress.Reset.Projection
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch Repair.Port
open BaseField.Windows FilterPilot
open scoped Classical
noncomputable section

variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Budget.Scale} {n m : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T R' T' : E.Row}
    {Z Z' : Finset (Index m)} {W : E.Watch R T Z} {Y : E.Watch R' T' Z'}
    {g g' : Ground m} {J : Projection W g} {J' : Projection Y g'}
    (h : ℝ) (j : ℤ)

namespace Clean
variable (C : Clean J J' (BaseField.Windows.lo h j - h/4) (BaseField.Windows.hi h j + h/4))
  (ρ : Labels (Fin n) (Fin m)) (f : Finset (Fin n) → ℝ)

def regionEquiv :
    Region h j J.active.layout.q ≃ Region h j J'.active.layout.q :=
  C.localEquiv

theorem minor_eq (U : Finset (Region h j J.active.layout.q)) :
    FilterPilot.localTable h j J.active.layout.q
      (Competitor.table J.active.layout.A (table (compose ρ g.labels) f)) U =
    FilterPilot.localTable h j J'.active.layout.q
      (Competitor.table J'.active.layout.A (table (compose ρ g'.labels) f))
      (U.map (C.regionEquiv h j).toEmbedding) := by
  simp only [FilterPilot.localTable,SignBase.minor,Competitor.table,table,
    sub_sub_sub_cancel_right,union_biUnion,Finset.map_map]
  exact congrArg₂ (· - ·) (congrArg f (C.projection_eq ρ U)) (congrArg f (C.initial_eq ρ))

theorem price_eq (x : Region h j J.active.layout.q) (x' : Region h j J'.active.layout.q)
    (i : Region h j J.active.layout.q) :
    FilterPilot.price J.active.layout x (table (compose ρ g.labels) f) i =
    FilterPilot.price J'.active.layout x' (table (compose ρ g'.labels) f)
      (C.regionEquiv h j i) := by
  let a := BaseField.Windows.lo h j - h/4
  let b := BaseField.Windows.hi h j + h/4
  have : Nonempty (Segment J a b) := ⟨x⟩
  let e := Function.Embedding.refl (Segment J a b)
  let P := slicePort J e
  let P' := slicePort J' (e.trans C.localEquiv.toEmbedding)
  have hu : (sliceList J a b).map P.e = block J.active.layout h j :=
    sliceList_map J a b
  have hu' : (sliceList J a b).map P'.e = block J'.active.layout h j := by
    change (sliceList J a b).map (inclusion J' a b ∘ C.localEquiv) = picked J' a b
    rw [← List.map_map,C.list_eq,sliceList_map]
  rw [FilterPilot.price,FilterPilot.price,← hu,← hu']
  refine corresponding_price P P' (sliceList J a b) (assign x) (assign x') i
    (C.regionEquiv h j i) (C.port_value ρ e f) ?_
  intro k
  have hx : assign x (P.e k) = k := by
    apply Subtype.ext
    exact assign_val J.active.layout x ((mem_block J.active.layout _).mpr k.property)
  have hx' : assign x' (P'.e k) = C.regionEquiv h j k := by
    apply Subtype.ext
    exact assign_val J'.active.layout x' ((mem_block J'.active.layout _).mpr
      (C.localEquiv k).property)
  rw [hx,hx']
  exact (C.regionEquiv h j).injective.eq_iff.symm

end Clean
end
end SFM.LiveProgress.Reset.Projection
