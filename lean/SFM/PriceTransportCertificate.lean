module

public import SFM.PriceTransportRefresh
public import SFM.PriceTransportRisk

/-!
# What a selected absolute-price stamp certifies

The support of the proposal need not already have passed the
accuracy test. Both its physical sampler and its hard per-path bound
are valid before any posterior restriction. On the acceptable event
the same stamp pays the dual norm from below and has a small bias.
-/

@[expose] public section
namespace SFM.PriceTransport.Model
open Finset Slab SlabSlack MeasuredSample RestrictionAudit InformationCost
open MeasuredSample.Mesh.Bin
open scoped Classical
noncomputable section

variable {α β γ ι Z : Type} [Fintype α] [Fintype β] [Fintype ι] [Fintype Z]
    [DecidableEq α] [DecidableEq β] [DecidableEq ι] [LinearOrder γ]
    {A : Model α β γ ι Z} {p : Schedule β} {s : Setup.Stamp β}
    {D : ι → ι → ℝ} {C₀ L₀ ε : ℝ} {h : History β} {f : Table β}

variable (hs : A.accepts p h s) (u : Rate ι p.m p.L p.J p.C)

include hs u

theorem accepts.measured : Measured h s.cost := by
  rw [← (unpack hs).2.2.1]
  exact Saved.measured (unpack hs).2.1 u

theorem accepts.timed (hb : 0 < p.B) :
    Timed h (calls α p.L p.J) (bits α ι Z p.m p.L p.J + (p.N+1))
      (reader β (Option ι)) (A.sample p s).payoff :=
  Saved.timed (unpack hs).2.1 u hb

theorem accepts.valid (hb : 0 < p.B) (hf : IsSubmodular f) :
    (A.sample p s).Valid (point f) :=
  Saved.valid (unpack hs).2.1 u hb hf

theorem accepts.nonneg (hf : IsSubmodular f) : 0 ≤ s.cost f := by
  rw [← (unpack hs).2.2.1]
  exact Saved.cap_nn (unpack hs).2.1 u hf

variable (hg : Mesh.Geometry D A.radii A.fields C₀ L₀)
    (hB : 2*C₀+2 ≤ (p.B:ℝ)) (hf : IsSubmodular f)

include hg hB hf

theorem accepts.bound (i : Fin (A.sample p s).n) :
    let d := A.sample p s
    2 * (|d.coeff f i| * Travel.cost D A.radii (d.left f i) (d.right f i)) ≤ s.cost f := by
  rw [← (unpack hs).2.2.1]
  have ha := (unpack hs).2.1
  exact mul_le_mul_of_nonneg_left (hg.bounded A.rank ha.1.2 hB
    (Saved.nonneg ha u hf) (Saved.real ha u hf) i) zero_le_two

variable (hFine : Mesh.Fine D A.radii C₀ p.N)
    (hε : (p.m:ℝ)^(-p.C) ≤ ε * ((p.B:ℝ) * Mesh.scale p.N))
    (he : 0 ≤ ε) (hq : p.Q f) (ha : A.successful p D L₀ f s)

include hFine hε he hq ha

theorem accepts.bias :
    ∑ x, |Slab.balanced (A.reference f) x - (A.sample p s).mean f x| ≤ ε * s.cost f := by
  rw [← (unpack hs).2.2.1]
  exact Saved.bias (unpack hs).2.1 u hg hB hf hFine
    (((unpack hs).2.2.2 f).mpr (ha hq).1 hq) hε he

theorem accepts.pays (hsmall : ε ≤ 1/8) :
    Transport.W (Travel.cost D A.radii) (Slab.balanced (A.reference f)) ≤ s.cost f := by
  rw [← (unpack hs).2.2.1]
  exact Saved.pays (unpack hs).2.1 u hg hB hf hFine
    (((unpack hs).2.2.2 f).mpr (ha hq).1 hq) hε he hsmall

end
end SFM.PriceTransport.Model

namespace SFM.PriceTransport.Threshold
open MeasuredSample MeasuredSample.Mesh MeasuredSample.Mesh.Bin InformationCost
noncomputable section

variable {α : Type} [Fintype α] {s : Budget.Scale} {n : ℕ}

theorem sample_calls (n : ℕ) : Cost n (sampleCost (levels n) (rounds n)) 6 := by
  unfold sampleCost
  push_cast
  have hc : Cost n 12 1 := Cost.c _ (by norm_num) (by norm_num)
  have hd : Cost n 14 1 := Cost.c _ (by norm_num) (by norm_num)
  have hq := Cost.trials n
  unfold rounds at hq
  push_cast at hq
  exact (((hc.mul (Cost.logs n)).add hd).add
    (hq.mul ((Cost.four n).add ((Cost.four n).mul (Cost.logs n)))))

theorem calls (h : Large s n) (ha : Fintype.card α ≤ n) :
    (Model.calls α (levels n) (rounds n):ℝ) ≤ s.p 1 := by
  unfold Model.calls maxCalls
  push_cast
  have h₈ : Cost n 8 1 := Cost.c _ (by norm_num) (by norm_num)
  have h₃ : Cost n 3 1 := Cost.c _ (by norm_num) (by norm_num)
  have hv := (((sample_calls n).maximum ((h₈.mul (Cost.logs n)).add (Cost.four n))).maximum
    (h₃.mul (Cost.logs n))).maximum ((h₈.mul (Cost.depth' h ha)).add (Cost.four n))
  unfold sampleCost rounds at hv
  push_cast at hv
  exact hv.le.trans (h.cost _ (by decide))

end
end SFM.PriceTransport.Threshold
