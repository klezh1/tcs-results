module

public import SFM.EpochCountsBallot
public import SFM.InternalPriceGeometry

/-!
# Deterministic reads and random pilots for the sparse part of a station

The measured bill includes all fresh and stored phases and all slots.
No row mask is needed to obtain this bound at first installation.
-/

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

variable (x : R.Samples P Y) (old : R.Phases) (proj : Finset α → Addr n) (G : Global n)

structure TrialInvoice where
  fixed : List (Addr n)
  bound : (fixed.length:ℝ) ≤ s.p 31999758
  fits : Schedule.Fits (R.trialPool P Y S hc hs x old) G
  cost : (Schedule.cost (R.trialPool P Y S hc hs x old) n:ℝ) ≤ s.p 31999840
  steps : ((R.trialPool P Y S hc hs x old).length:ℝ) ≤ s.p 31999825
  receipts : ∀ j i w a z, ∃ reads, (R.trialJob P Y S hc hs x old j i w a z).Receipts proj G reads ∧
      reads ⊆ fixed

theorem trial_invoice (h : Large s n) (hm : Fintype.card V ≤ n+2)
    (hk : ((univ.image H.q).card : ℝ) ≤ 863*s.p 31999680)
    (he : Fintype.card (Entries V κ n) ≤ overhead n^16) (hg : G.Sized)
    (hw : Parameters.capacity n ≤ G.bound) :
    Nonempty (R.TrialInvoice P Y S hc hs x old proj G) := by
  have hi : Fintype.card P.Index ≤ n := by
    rw [Fintype.card_coe]
    exact card_image_le.trans (card_univ.le.trans hs)
  have hu (c : R.Ballot) : R.height c.1 c.2.1 / (R.height c.1 c.2.1 / b) ≤ s.p 65 := by
    have hp := (R.sparseBands P c.1 c.2.1).positive
    rw [div_div_eq_mul_div,mul_comm,mul_div_cancel_right₀ _ hp.ne']
    exact S.upper.trans (s.mono (by decide))
  let F (c : R.Ballot) := Sparse.Parity.installed P.layout c.2.1.2
    (R.jobs P Y S hc hs x old c) h (R.sparseBands P c.1 c.2.1).positive hi
    (h.sparse_pool hm hi R.tick) (P.profile_count hk) (hu c)
  have Q : Install.Bundle s n (fun c => Install.pool (R.actions P Y S hc hs x old c)) :=
    Install.Bundle.of_family (b := R.actions P Y S hc hs x old) h.reserve_price F
  have hL (c : R.Ballot) := Sparse.Parity.receipts P.layout c.2.1.2
    (R.jobs P Y S hc hs x old c) proj G h hi (h.sparse_pool hm hi R.tick)
    (P.profile_count hk) (hu c) R.tick (R.sparseBands P c.1 c.2.1) (R.height_bound c.1 c.2.1) hg hw
  choose l hl hmem using hL
  have hq := R.ballot_count he
  refine ⟨⟨univ.toList.flatMap l,?_,Q.fits h.reserve_price hq hg hw,
    Q.charge h.reserve_price hq,Q.count h.reserve_price hq,?_⟩⟩
  · rw [List.length_flatMap, Finset.sum_map_toList]
    exact Install.Bundle.total (e:=31999750) h.reserve_price hq (fun c => (l c).length) hl
  · intro j i w a z
    let c : R.Ballot := ⟨j,i,a,z⟩
    obtain ⟨reads,hr,hl⟩ := hmem c w
    exact ⟨reads,hr,fun _ hi => List.mem_flatMap.mpr ⟨c,mem_toList.mpr (mem_univ _),hl hi⟩⟩

variable {R P Y S hc hs x old proj G} (B : R.TrialInvoice P Y S hc hs x old proj G)

theorem TrialInvoice.covered {paid : List (Addr n)} {acts : List (Instruction α P.Index)}
    (hfixed : B.fixed ⊆ paid) (hpool : R.trialPool P Y S hc hs x old ⊆ acts)
    (j : Entries V κ n) (i : R.Groups j) (w : Rows (n^2)) (a z : Fin (repeats n)) :
    (R.trialJob P Y S hc hs x old j i w a z).T.acts ⊆ acts ∧
      ∃ reads, (R.trialJob P Y S hc hs x old j i w a z).Receipts proj G reads ∧ reads ⊆ paid := by
  obtain ⟨reads,hr,hs'⟩ := B.receipts j i w a z
  exact ⟨fun _ hI => hpool (R.contains P Y S hc hs x old j i w a z hI),
    reads,hr,fun _ hi => hfixed (hs' hi)⟩

end
end SFM.LiveProgress.Reset.Design
