module

public import SFM.InternalPriceSortIdle
public import SFM.SparsePatchCover
public import SFM.FiniteMenuLedger

/-! # Reconstructing the funded physical pilot schedule on a refreshed row -/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate Sparse.Parity BaseField InformationCost InternalPrice
open FiniteMenu FiniteMenu.Parameters FiniteMenu.Catalogue
open scoped Classical
noncomputable section

variable {V Ω σ κ α : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d b : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  (Y : R.Plans P) (S : Sparse.Subdivision s b)
  (hc : 2 * Boost.distortion (Fintype.card V) ≤ s.p 1)
  (hs : Fintype.card α ≤ n)
  (x : R.Samples P Y) (old : R.Phases)

variable (j : Entries V κ n) (i : R.Groups j) (w : Rows (n^2))

theorem patch_cover_coarse (a z : Fin (repeats n))
    (hr : ¬ R.height j i ≤ s.n ^ ((-1:ℝ)/3)) :
    (R.trialJob P Y S hc hs x old j i w a z).T.acts =
      R.patchActs P Y S hc hs x old j i w a z (R.rowMarks P Y S hc hs x old j i w a z) := by
  by_cases hv : Nonempty (Region (R.height j i) i.2 w P.layout.q)
  · let v := Classical.choice hv
    rw [R.patchActs_eq P Y S hc hs x old j i w a z _ v,trialJob,
      (Y j).ordinal_acts i w (R.prepared P j i S hc) (Sparse.reference P.layout hs)
        (x j i w a).1 (x j i w a).2 (old j i w z) v]
    exact congrArg (List.map (fun I => ((R.rowPort P hs j i w v).push I).anchor))
      ((R.rowCanon P Y S hc hs x old j i w a z).coarse_eq _
        (R.ordered_row P Y S hc hs x old j i w a z hr))
  rw [trialJob,(Y j).program_empty i w (R.prepared P j i S hc)
    (Sparse.reference P.layout hs) (x j i w a).1 (x j i w a).2 (old j i w z) hv,
    patchActs,dite_eq_right hv]

theorem trial_sublist (a z : Fin (repeats n)) :
    (R.trialJob P Y S hc hs x old j i w a z).T.acts.Sublist
      (R.trialPool P Y S hc hs x old) := by
  let c : R.Ballot := ⟨j,i,a,z⟩
  exact (Install.sublist (R.actions P Y S hc hs x old c) w).trans
    (Install.sublist (fun t => Install.pool (R.actions P Y S hc hs x old t)) c)

theorem trial_fits (G : Global n) (h : Large s n) (hm : Fintype.card V ≤ n+2)
    (hk : ((univ.image H.q).card : ℝ) ≤ 863*s.p 31999680)
    (he : Fintype.card (Entries V κ n) ≤ overhead n^16) (hg : G.Sized)
    (hw : Parameters.capacity n ≤ G.bound) (a z : Fin (repeats n)) :
    Schedule.Fits (R.trialJob P Y S hc hs x old j i w a z).T.acts G := by
  obtain ⟨B⟩ := R.trial_invoice P Y S hc hs x old (fun _ => ∅) G h hm hk he hg hw
  exact B.fits.portion (R.trial_sublist P Y S hc hs x old j i w a z)

variable {f : Ω → Addr n → ℝ} {ρ : RestrictionAudit.Labels (Fin n) α}
    {l : List (Addr n)} {rows : Finset Ω} {fresh : R.FreshRows}

theorem rowPool_funded (hf : fresh j i w)
    (hp : Funded P f ρ l rows
      (R.patchPool P Y S hc hs x old fresh (R.rowMarks P Y S hc hs x old)))
    (ho : ∀ a z hr, Funded P f ρ l rows (R.commonActs P Y S hc hs x old j i w a z hr)) :
    Funded P f ρ l rows (R.rowPool P Y S hc hs x old j i w) := by
  refine Install.Funded.pooled.mpr ?_
  rintro ⟨a,z⟩
  have h := hp.restrict (R.patchPool_mem P Y S hc hs x old fresh _ j i w hf a z)
    (List.Subset.refl _) (Subset.refl _)
  change Funded P f ρ l rows (R.trialJob P Y S hc hs x old j i w a z).T.acts
  by_cases hr : R.height j i ≤ s.n ^ ((-1:ℝ)/3)
  · exact (h.combine (ho a z hr)).restrict (R.patch_cover_fine P Y S hc hs x old j i w a z hr)
      (List.Subset.refl _) (Subset.refl _)
  rw [R.patch_cover_coarse P Y S hc hs x old j i w a z hr]
  exact h

theorem rowPool_of_mask (hf : fresh j i w)
    (hp : Funded P f ρ l rows (R.maskPool P Y S hc hs x old fresh)) :
    Funded P f ρ l rows (R.rowPool P Y S hc hs x old j i w) :=
  hp.restrict (R.mask_row P Y S hc hs x old fresh j i w hf)
    (List.Subset.refl _) (Subset.refl _)

end
end SFM.LiveProgress.Reset.Design
