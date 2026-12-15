module

public import SFM.EpochCountsReadout
public import SFM.EpochCountsPrefix

/-!
# The controller ledger equals the matching history

The ledger on the local board contains exactly the current birth's
entries in the complete archive. In particular a proposed update has
the same supports for every earlier timestamp as the global schedule.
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

def panel (F : Program T ι B H M) (π : Input n ι) (D : Grid s n)
    (a : Point ι (Reply I) B T) (t b : ℕ) :=
  ((F.table π).archive (labels π) s D.radius t a).part b

theorem Busy.no_check (hb : F.Busy π a t k) (j : ℕ) (h : t < j) (h' : j < k) :
    ¬(F.table π).check j a := by
  obtain ⟨p,hp⟩ := hb _ h h'
  change ¬ (F.run π).readAt _ _ _ _ False check j a
  unfold read at hp
  simp [Macro.readAt,hp]

theorem Busy.panel (hb : F.Busy π a t k) (h : t < k) (D : Grid s n) (b : ℕ) :
    F.panel π D a k b = F.panel π D a (t+1) b := by
  unfold Program.panel
  rw [(F.table π).unchanged _ _ _ a h (fun j hj hj' => hb.no_check j hj hj')]

namespace Valid
variable (v : F.Valid A s π) (c : F.Records A π ρ)
include v c

theorem extended (w : F.Here π a t u) (he : u.data.stage = .work g b E d)
    (hp : (ρ g d).frozen.ledger = F.panel π D a t b) :
    ((ρ g d).frozen.ordinary (target π) b t (u.rows w.positive)).ledger =
      F.panel π D a (t+1) b := by
  have h := v.at_work w he
  unfold panel at *
  rw [← (F.table π).step,(F.table π).present _ h.1,v.notice c w he,ordinary w]
  rw [Ledger.extend_part _ b _ _ t
    ((EpochCounts.Ground.names g).launch b (Readout.raw (bits (target π)) (ρ g d).frozen.μ.p)) rfl]
  unfold Frozen.ordinary
  dsimp only
  unfold EpochCounts.Names.after
  rw [hp]

theorem ledger (w : F.Here π a t u) (he : u.data.stage = .work g b E d) :
    (ρ g d).frozen.ledger = F.panel π D a t b := by
  refine v.chain c (fun j _ b R => R.frozen.ledger = F.panel π D a j b) ?_ ?_ w he
  · intro j _ _ _ _ m h _ hb
    rw [hb.panel h,panel,(F.table π).empty_prefix]
    rfl
  · intro j r h g b E d he' ih m h' _ hb
    rw [hb.panel h',Registers.after_ledger]
    exact v.extended c h he' ih

theorem updated (w : F.Here π a t u) (he : u.data.stage = .work g b E d) :
    ((ρ g d).frozen.ordinary (target π) b t (u.rows w.positive)).ledger =
      F.panel π D a (t+1) b :=
  v.extended c w he (v.ledger c w he)

abbrev rosterAt (w : F.Here π a t u) (he : u.data.stage = .work g b E d) :=
  EpochCounts.Ground.roster g (U := F.table π) (X := labels π) (a := a)
    (by intros; rfl) (tag T b) (v.at_work w he).2.2.symm (fun e => F.free π e a false)

theorem support (w : F.Here π a t u) (he : u.data.stage = .work g b E d)
    (hn : s.n = (n : ℝ)) (j : D.Radius) (p : ℕ) (hp : p ≤ t) :
    (((ρ g d).visit t (u.rows w.positive) E).stack (target π) b).support j p =
      ((v.rosterAt w he).stack D hn).support j p := by
  refine Eq.trans ?_ ((v.rosterAt w he).from_prefix D hn w.time j p hp)
  let P := (F.table π).archive (labels π) s D.radius (t+1) a
  let Z := EpochCounts.Ground.names g
  change (Z.stack D ((ρ g d).frozen.ordinary (target π) b t (u.rows w.positive)).ledger b).support j p =
    (Z.stack D P (((F.table π).born (tag T b)).time a)).support j p
  rw [v.updated c w he,(v.at_work w he).2.1]
  ext i
  rw [Z.member,Z.member,panel,Ledger.support_part]

end Valid
end
end SFM.Prior.Control.Program
