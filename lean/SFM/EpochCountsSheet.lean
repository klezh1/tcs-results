module

public import SFM.EpochCountsReplay

/-!
# Agreement of all four persistent matchings with the local sheet

Marking is an independent action at a subset of the ordinary visits.
Between these visits the four lists are unchanged. A current extension
is a prefix of the same public matching used in the crossing proofs.
-/

@[expose] public section
namespace SFM.Prior.Control.Program
open Finset Budget Movement Resample RestrictionAudit InformationCost Information
open EpochCounts (Grid Readout Ledger)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι I J B : Type} [Fintype ι] [Fintype I] [Fintype B]
  {H : Ground n → Type} {s : Scale} {D : Grid s n} {ρ : Access D ι H}
  {M : Kernels.Menu (SetAt n) I J}
  {F : Program T ι B H M} {A : Review T ι H} {π : Input n ι}
  {a : Point ι (Reply I) B T} {t k : ℕ} {u : Node T ι H}
  {g : Ground n} {b : ℕ} {E : Epoch g ι} {d : H g}

abbrev lists (F : Program T ι B H M) (π : Input n ι) (s : Scale)
    (a : Point ι (Reply I) B T) (t b : ℕ) :=
  (F.book π).sheet s (labels π) Sum.inl (tag T b) a t

theorem Busy.lists (hb : F.Busy π a t k) (h : t < k) (s : Scale) (b : ℕ) :
    F.lists π s a k b = F.lists π s a (t+1) b :=
  (F.book π).unchanged _ _ _ _ _ h
    (fun j hj hj' hp => hb.no_check j hj hj' hp.1.2.2)

namespace Valid
variable (v : F.Valid A s π) (c : F.Records A π ρ)
include v c

theorem append (w : F.Here π a t u) (he : u.data.stage = .work g b E d)
    (hm : (F u).marking)
    (h : (ρ g d).frozen.sheet.pairs = F.lists π s a t b) :
    (((ρ g d).visit t (u.rows w.positive) E).next (target π) b (v.good c w he hm)).sheet.pairs =
      F.lists π s a (t+1) b := by
  have hp : (F.book π).awake (tag T b) t a := ⟨(v.at_work w he).1,
    (read_at False (fun u => (F u).marking) w.state).mpr hm⟩
  have hz : (fun b => (EpochCounts.Ground.names g).label
      (if b then (EpochCounts.Ground.names g).hi else (EpochCounts.Ground.names g).lo))
      = (Sum.inl : Bool → Index n) := by funext x; cases x <;> rfl
  funext m
  rw [lists,(F.book π).chosen,ite_eq_left hp,v.notice c w he,v.reading w he]
  let R := (ρ g d).frozen
  let Q := EpochCounts.Ground.names g
  change EpochCounts.Selection.extend ((ρ g d).frozen.sheet.pairs m)
    (EpochCounts.Marking.batch s (fun b => Q.label (if b then Q.hi else Q.lo))
      (Q.launch b (Readout.raw (bits (target π)) R.μ.p))
      (EpochCounts.Marking.reading (bits (target π)) (u.rows w.positive).p E.keep) t m) = _
  rw [h,hz]

theorem sheet (w : F.Here π a t u) (he : u.data.stage = .work g b E d) :
    (ρ g d).frozen.sheet.pairs = F.lists π s a t b := by
  refine v.chain c (fun j _ b R => R.frozen.sheet.pairs = F.lists π s a j b) ?_ ?_ w he
  · intro j r h g hs m hlt _ hb
    have hh : ((F.table π).born (tag T j)).time a = j := (v.ordered.setup_at h hs).2
    rw [hb.lists hlt,lists,(F.book π).unchanged _ _ _ _ _ (Nat.zero_le _)]
    · rfl
    · intro i _ hi hp
      exact (Nat.le_of_lt_succ hi).not_gt (hh.symm.trans_lt hp.1.1)
  · intro j r h g b E d hs ih m hlt _ hb
    rw [hb.lists hlt]
    by_cases hm : (F r).marking
    · rw [Registers.after_mark _ _ _ _ _ _ hm (v.good c h hs hm)]
      exact v.append c h hs hm ih
    · have hn : ¬(F.book π).awake (tag T b) j a :=
        fun hp => hm ((read_at False (fun u => (F u).marking) h.state).mp hp.2)
      rw [Registers.after_plain _ _ _ _ _ _ hm,lists,(F.book π).no_step _ _ _ _ _ hn]
      exact ih

theorem selected (w : F.Here π a t u) (he : u.data.stage = .work g b E d)
    (hm : (F u).marking) (m : EpochCounts.Marking.Test) :
    (((ρ g d).visit t (u.rows w.positive) E).next
      (target π) b (v.good c w he hm)).sheet.pairs m ⊆
      (F.book π).selected s (labels π) Sum.inl (tag T b) m a := by
  rw [v.append c w he hm (v.sheet c w he)]
  exact ((F.book π).offers _ _ _ _ m).grows a (Nat.succ_le_succ w.time)

end Valid
end
end SFM.Prior.Control.Program
