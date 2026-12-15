module

public import SFM.LiveProgressSite

/-!
# Replaying an earlier site on a smaller support and a longer history

The new incumbent is no worse on the rows that remain. Thus each low
slab already had its bit agreement certificate on the old site. We keep
the old width readings and tail count but use a provisional price.
-/

@[expose] public section
namespace SFM.LiveProgress.Site
open Finset Slab SlabSlack Kernels FiniteMenu RestrictionAudit Interleave
open scoped Classical
noncomputable section

variable {γ α ι σ : Type} {β Ω : Type*}
    [Fintype γ] [Fintype α] [Fintype ι] [Fintype σ]
    [DecidableEq γ] [DecidableEq α] [DecidableEq ι]
    [LinearOrder β] {r : α ↪ β} {t : Scale ι}
    {ν μ : Law Ω} {f : Ω → Finset γ → ℝ} {K : Finset (Form (Finset γ))}
    {l m : List (Finset γ)} {ρ : Labels γ α} {D : Layout α ι σ}
    (H : Site ν f K l ρ D)
    (reply : Reply μ f K m) (hl : l ⊆ m) (hs : μ.support ⊆ ν.support)

def extend (reply : Reply μ f K m) (hl : l ⊆ m) (hs : μ.support ⊆ ν.support) :
    Site μ f K m ρ D where
  reply := reply
  comparisons := H.comparisons
  legal o ho := H.legal o (hs ho)
  X := H.X
  minimum o ho := H.minimum o (hs ho)
  paid U hU := hl (H.paid U hU)
  L := H.L
  widths o ho := H.widths o (hs ho)

theorem improves (o : Ω) (ho : o ∈ μ.support) :
    f o (H.extend reply hl hs).incumbent ≤ f o H.incumbent :=
  ((H.extend reply hl hs).readings o ho).best _ (hl H.known)

theorem low_subset (o : Ω) (ho : o ∈ μ.support) :
    (H.extend reply hl hs).low o ⊆ H.low o := by
  intro z hz
  obtain ⟨hu,U,hU,hz⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hu,U,hU,hz.trans_le (H.improves reply hl hs o ho)⟩

variable {H}

def Measurements.extend (U : H.Measurements r t) (reply : Reply μ f K m)
    (hl : l ⊆ m) (hs : μ.support ⊆ ν.support) :
    (H.extend reply hl hs).Measurements r t where
  B _ := 0
  M o := Transport.W t.cost (balanced ((H.extend reply hl hs).visit r o).g)
  N := U.N
  nonneg _ _ := le_rfl
  calibrated _ _ := le_rfl
  retained o ho z hz := U.retained o (hs ho) z (H.low_subset reply hl hs o ho hz)
  tail o ho := (card_le_card (H.low_subset reply hl hs o ho)).trans (U.tail o (hs ho))

end
end SFM.LiveProgress.Site
