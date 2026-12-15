module

public import SFM.EpochCountsSheet
public import SFM.EpochCountsSums
public import SFM.EpochCountsExplain

/-!
# Accounting for each proposed local marked set

A witness in the global ledger is produced for every local label,
including the labels proposed at a failed cap check. The old marked
set is charged by induction and repeated labels keep their original
birth tag.
-/

@[expose] public section
namespace SFM.Prior.Control.Program.Valid
open Finset Budget Movement Resample RestrictionAudit InformationCost Information
open EpochCounts (Grid Readout Ledger)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι I J B : Type} [Fintype ι] [Fintype I] [Fintype B]
  {H : Ground n → Type} {s : Scale} {D : Grid s n} {ρ : Access D ι H}
  {M : Kernels.Menu (SetAt n) I J}
  {F : Program T ι B H M} {W : Task T ι H} {π : Input n ι}
  {a : Point ι (Reply I) B T} {t : ℕ} {u : Node T ι H}
  {g : Ground n} {b : ℕ} {E : Epoch g ι} {d : H g}

variable (v : F.Valid (W.review s π) s π) (hn : s.n = (n:ℝ))

def Holds (D : Grid s n) (a : Point ι (Reply I) B T) (b : ℕ)
    (g : Ground n) (S : Finset (Index g.size)) :=
  ∀ i ∈ S, (b,g.origin i) ∈ (v.counts hn D).labels a

variable (c : F.Records (W.review s π) π ρ)
include v hn c

theorem zero_holds (w : F.Here π a t u) (he : u.data.stage = .work g b E d)
    (hm : (F u).marking) {i j : Index g.size}
    (hi : g.origin i ∈ EpochCounts.Ground.active g) (hne : i ≠ j)
    (hz : ((ρ g d).visit t (u.rows w.positive) E).gapAt (target π) i j = 0) :
    (b,g.origin i) ∈ (v.counts hn D).labels a := by
  obtain ⟨ht,hb,ha⟩ := v.at_work w he
  have hp : (F.book π).awake (tag T b) t a := ⟨ht,
    (read_at False (fun u => (F u).marking) w.state).mpr hm⟩
  have h₀ : ((F.book π).row (labels π) (tag T b) t a).joint (g.origin i) (g.origin j) = 0 := by
    rw [v.reading w he]
    exact hz
  rw [←ha] at hi
  let _ : DecidableEq (Index n) := fun i j => Classical.propDecidable (i = j)
  apply mem_union_right
  rcases j with b'|j
  · apply mem_union_left
    have h := (F.book π).fixed _ _ D hn (v.calibration hn) W.hn (v.regular c)
      w.support hp hi b' h₀
    rwa [hb] at h
  · apply mem_union_right
    have hj : g.origin (.inr j) ∈ (F.table π).active (tag T b) a := by
      rw [ha]
      exact MemoryAt.free_origin (by simp) (by simp)
    have h := (F.book π).zero_mark (labels π) w.support hp ht.1 hi hj
      (g.origin_injective.ne hne) h₀
    rwa [hb] at h

theorem advance_holds (w : F.Here π a t u) (he : u.data.stage = .work g b E d)
    (hm : (F u).marking) (ho : v.Holds hn D a b g (ρ g d).frozen.old) :
    v.Holds hn D a b g (((ρ g d).visit t (u.rows w.positive) E).marks (target π) b) := by
  intro i hi
  let Y := (ρ g d).visit t (u.rows w.positive) E
  have hg := v.good c w he hm
  obtain ⟨hl,hh,hr⟩ := Y.explain (target π) b hg hi
  have hb := (v.at_work w he).2.1
  rcases hr with old|⟨k,hk,hp⟩|⟨m,p,hp,hx⟩|⟨j,hj,hz⟩
  · exact ho i old
  · change i ∈ (Y.stack (target π) b).support k t at hp
    unfold Y at hp
    rw [v.support c w he hn k t le_rfl] at hp
    have hx := ((v.rosterAt w he).mem D hn).mp hp
    have ht := EpochCounts.Levels.tagged _ hx
    rw [hb] at ht
    let _ : DecidableEq (Index n) := fun i j => Classical.propDecidable (i = j)
    exact mem_union_left _ (mem_union_left _
      (mem_biUnion.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩,ht⟩))
  · have h := (F.book π).pending _ _ D hn (v.calibration hn) W.hn w.support
      (v.selected c w he hm m hp) hx
    rwa [hb] at h
  · exact v.zero_holds hn c w he hm (MemoryAt.free_origin hl hh) hj hz

theorem previous_holds (w : F.Here π a t u) (he : u.data.stage = .work g b E d) :
    v.Holds hn D a b g (ρ g d).frozen.old := by
  refine v.chain c (fun _ g b R => v.Holds hn D a b g R.frozen.old) ?_ ?_ w he
  · intro _ _ _ _ _ _ _ _ _ i hi
    exact (notMem_empty _ hi).elim
  · intro j r h g b E d he' ih _ _ _ _
    by_cases hm : (F r).marking
    · have hg := v.good c h he' hm
      rw [Registers.after_mark _ _ _ _ _ _ hm hg]
      have h' := v.advance_holds hn c h he' hm ih
      rw [MemoryAt.marks_eq _ _ _ hg] at h'
      exact h'
    · rw [Registers.after_plain _ _ _ _ _ _ hm]
      exact ih

theorem holds (w : F.Here π a t u) (he : u.data.stage = .work g b E d)
    (hm : (F u).marking) :
    v.Holds hn D a b g (((ρ g d).visit t (u.rows w.positive) E).marks (target π) b) :=
  v.advance_holds hn c w he hm (v.previous_holds hn c w he)

theorem size (w : F.Here π a t u) (he : u.data.stage = .work g b E d)
    (hm : (F u).marking) :
    ((((ρ g d).visit t (u.rows w.positive) E).marks (target π) b).card : ℝ) ≤
      (v.counts hn D).atBirth a b := by
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun i => (b,g.origin i))
  · exact fun i hi => mem_filter.mpr ⟨v.holds hn c w he hm i hi,rfl⟩
  · exact fun _ _ _ _ h => g.origin_injective (congrArg Prod.snd h)

end
end SFM.Prior.Control.Program.Valid
