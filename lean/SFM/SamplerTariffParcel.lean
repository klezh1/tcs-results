module

public import SFM.SamplerTariffCut

/-!
# The sparse parcel for a word

Only the two mask loads are needed. The price bound is required after
the first cache. The absolute bounds apply to every parcel.
-/

@[expose] public section
namespace SFM.Prior.Control.Station.FrontLaw.Pilots
open Finset Budget Movement RestrictionAudit InformationCost
open LiveProgress LiveProgress.Reset LiveProgress.Reset.Projection
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Scale}
    {G : Grid s n} {C : Ground n → Type} {g : Ground n}
    {M : FiniteMenu.Global n} {π : Input n ι} {b t : ℕ}
    {E : Epoch g ι} {f : File s G ι C g} {u : Desk T G ι C}
    {hu : u.positive} {hn : 2 ≤ n} {L : Inventory T G ι C}
    {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}
    {R : Station L M π hn t u hu b E f K} {l : List (SetAt n)} {r : Reply M.I}
    {h : Large s n} {hf : R.Purchase (front T G C π h) (3/16) l}
    {D : R.FrontLaw l r} (B : D.Pilots hf) (w : D.Word hf)

local notation "P₀" => R.center.projection.active
local notation "D₀" => R.design h
local notation "Y₀" => R.picture.strips h
local notation "S₀" => And.left h.split_rate.choose_spec
local notation "V₀" => h.boost R.center.birth.card
local notation "A₀" => le_trans (le_of_eq (Fintype.card_fin E.live.size)) (le_trans E.live.size_le g.size_le)
local notation "π₀" => RestrictionAudit.expand E.restriction.labels


private theorem small_share {j : ℕ} {y z : ℝ}
    (hj : j ≤ 8191) (hy : y ≤ (overhead n:ℝ)^j*z) (h : Large s n)
    (hz : f.cache ≠ none → z ≤ changedUnits π u hu b E f) (hc : f.cache ≠ none) :
    y ≤ 1/32 * budget π u hu b E f :=
  sparse_changed π u hu b E f h hj
    (hy.trans (mul_le_mul_of_nonneg_left (hz hc) (by positivity)))

theorem sparseRows (full patch : (R.design h).FreshRows) (z : ℝ) (hM : M.Ready)
    (hn' : 0 ≤ z) (hu' : z ≤ s.p 31999750)
    (hp : f.cache ≠ none → z ≤ changedUnits π u hu b E f)
    (hl : (D₀).Loads P₀ full z) (ht : (D₀).PatchLoads P₀ patch z) :
    ∃ a : R.Parcel, ∃ I : B.fullInvoice w full z,
      I.fixed ⊆ a.fixed ∧ B.fullPool w full ⊆ a.pool ∧
      B.commonDeposit w full ⊆ a.fixed ∧ B.commonSchedule w full ⊆ a.pool ∧
      B.patchDeposit w patch ⊆ a.fixed ∧ B.patchSchedule w patch ⊆ a.pool := by
  obtain ⟨I,il,ic,ix⟩ := B.fresh_bill w full z hM hn' hl
  have A := B.common_bill w full z hM hn' hl
  have P := B.patch_bill w patch z hM hn' hu' ht
  have hc := B.bank_bill w full z hn' hl
  have hd := B.cut_bill w patch z hn' ht
  have ha := (add_le_add hc A.price).trans (Design.mask_double hn')
  let a := R.sparseParcel h (B.fullPool w full) (B.commonSchedule w full)
    (B.patchSchedule w patch) I.fixed (B.commonDeposit w full) (B.patchDeposit w patch)
    I.fits A.fits P.fits il A.steps P.steps ic A.cost P.cost ix
    (Design.readList_limit h hu' (by decide) hc) (Design.readList_limit h hu' (by decide) hd)
    (small_share (by decide) I.price h hp) (small_share (by decide) ha h hp)
    (small_share (by decide) P.price h hp) (small_share (by decide) hd h hp)
  refine ⟨a,I,?_,?_,?_,?_,?_,?_⟩
  · exact fun _ e => List.mem_append.mpr (.inl (List.mem_append.mpr (.inl e)))
  · exact fun _ e => List.mem_append.mpr (.inl (List.mem_append.mpr (.inl e)))
  · exact fun _ e => List.mem_append.mpr (.inl (List.mem_append.mpr (.inr e)))
  · exact fun _ e => List.mem_append.mpr (.inl (List.mem_append.mpr (.inr e)))
  · exact fun _ e => List.mem_append.mpr (.inr e)
  · exact fun _ e => List.mem_append.mpr (.inr e)

end
end SFM.Prior.Control.Station.FrontLaw.Pilots
