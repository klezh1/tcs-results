module

public import SFM.EpochCountsPosting

/-!
# No repeated charge at the same low bundle slot

We evaluate the past local pieces on the growing support of the full
trajectory, retaining the actual deck chosen at launch. A recurring
label forces the whole binary block to have remained unchanged.
-/

@[expose] public section
namespace SFM.Prior.Control.Program
open Finset Budget Movement Resample RestrictionAudit InformationCost Information
open Ticks.History (matchingFactor)
open EpochCounts (Grid Slot decks)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι I J B : Type} [Fintype ι] [Fintype I] [Fintype B]
  {H : Ground n → Type} {s : Scale} {D : Grid s n} {ρ : Access D ι H}
  {M : Kernels.Menu (SetAt n) I J}
  {F : Program T ι B H M} {A : Review T ι H} {W : Task T ι H} {π : Input n ι}
  {a : Point ι (Reply I) B T} {t j k : ℕ} {u : Node T ι H}
  {g : Ground n} {b : ℕ} {E : Epoch g ι} {d : H g}

namespace Posting
variable (P : F.Posting π a g b t) (Q : F.Posting π a g b j)
  (v : F.Valid A s π) (c : F.Records A π ρ) (hn : s.n = (n:ℝ))

def deck (ρ : Access D ι H) :=
  decks D ((EpochCounts.Ground.names g).first (bits (target π)) (P.saved ρ).base.μ)

include v c

theorem replayed (w : Slot D (Index g.size)) :
    (P.saved ρ).piece (target π) b w =
    ((v.rosterAt Q.here Q.stage).stack D hn).piece (Q.deck ρ) t w.1 w.2 := by
  unfold MemoryAt.piece
  rw [P.shared Q v c]
  exact EpochCounts.Stack.same_piece (Q.deck ρ) (v.support c P.here P.stage hn) w.1 w.2

include hn

theorem apart (h : t < j) (w : Slot D (Index g.size)) (hw : D.radius w.1 ≤ s.p (-960000)) :
    Disjoint (P.paid ρ w) (Q.paid ρ w) := by
  refine disjoint_left.mpr ?_
  intro i hi hj
  obtain ⟨hp,_⟩ := P.paid_mem hi
  obtain ⟨hq,hne⟩ := Q.paid_mem hj
  obtain ⟨l,hl,hj',R,hr⟩ := v.recent c Q.here Q.stage P h
  change (Q.register ρ).latest = some (R.saved ρ) at hr
  apply hne
  rw [hr]
  change _ = (R.saved ρ).piece (target π) b w
  rw [P.replayed P v c hn] at hp
  rw [Q.replayed P v c hn] at hq
  rw [Q.replayed P v c hn,R.replayed P v c hn]
  rcases w with ⟨k,_|⟨m,f,r⟩⟩
  · simp only [EpochCounts.Stack.piece,ite_eq_right (not_lt.mpr hw)]
  · change D.radius k ≤ s.p (-960000) at hw
    simp only [EpochCounts.Stack.piece,ite_eq_left hw] at hp hq ⊢
    let C := (P.deck ρ k).counter (((v.rosterAt P.here P.stage).stack D hn).grows k) m f
    exact (C.agree hq hp).trans (C.persists hp hq hl hj'.le).symm

theorem endpoint (w : Slot D (Index g.size)) :
    P.paid ρ w ⊆ ((v.rosterAt Q.here Q.stage).stack D hn).support w.1 T := by
  intro i hi
  have hp := (P.paid_mem hi).1
  rw [P.replayed Q v c hn] at hp
  let S := (v.rosterAt Q.here Q.stage).stack D hn
  exact S.grows w.1 P.here.time (S.inside (Q.deck ρ) t w.1 w.2 hp)

end Posting
end
end SFM.Prior.Control.Program
