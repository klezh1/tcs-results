module

public import SFM.PriorStation

/-!
# Which observations remain to be constructed?

Only a live, nonempty, under-limit station requires a physical batch.
An installation must preserve the inventory on the very transcript on
which its guard passes. On a free visit, the inventory must persist as
the registers advance. A decision uses the already paid addresses or
makes one of the profitable observations in the common menu.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Scale}
  {G : Grid s n} {C : Ground n → Type} {g : Ground n}

variable {M : FiniteMenu.Global n} {π : Input n ι} {b t : ℕ}
    {E E' : Epoch g ι} {f d : File s G ι C g} {B : Type} [Fintype B]
    {u v : Desk T G ι C} {hu : u.positive} {hn : 2 ≤ n}

variable {L : Inventory T G ι C}
    {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}

namespace Station

variable (R : Station L M π hn t u hu b E f K)

def bought (p : Refresh.CachePlan ι B M (C g)) : Prop :=
  Refresh.Offer (π := π) p b E f hu ∧ ∀ l c,
    Refresh.Saved p b E f hu K R.center.checked l c →
    L.holds ((Refresh.proposal p b E f hu K R.center.checked).finish π u l) b E
      (Refresh.updated b E f hu K R.center.checked c)

def current : Prop :=
  L.holds u b E (f.afterTest π b u.data.past.time (u.rows hu) E K R.center.checked)

def decision (M : FiniteMenu.Global n) (B : Type) [Fintype B]
    (π : Input n ι) (u : Desk T G ι C) (hu : u.positive) (E : Epoch g ι) : Prop :=
  (∃ x : SetAt n, ∀ i, 0 < u.weight i → E.keep i → IsMinimizer (π.sample i).val x) ∨
    ∃ e : TrialAt M π.sample B s u, (testsAt M π.sample B s u hu).profitable s e

include R

theorem buy {p : Refresh.CachePlan ι B M (C g)}
    (ha : Refresh.active π b u.data.past.time (u.rows hu) E f) (hp : R.bought p) :
    HasRoute B M.observation (L.task M π hn) π M.target u hu := by
  refine ⟨_,Refresh.route p b E f hu K R.center.checked R.center.legal R.work.stage R.running
    R.work.remembered R.work.uniform R.work.ready R.credit ha hp.1 R.swept R.center.drift ?_⟩
  intro l c h
  exact R.updated (d := Refresh.updated b E f hu K R.center.checked c)
    rfl rfl rfl (fun he => nomatch he) h.stage h.remembered h.uniform h.ready h.paid h.previous
    (hp.2 l c h)

theorem observe (ha : ¬Refresh.active π b u.data.past.time (u.rows hu) E f)
    (known : R.current) (hd : decision M B π u hu E) :
    HasRoute B M.observation (L.task M π hn) π M.target u hu := by
  rcases hd with ⟨x,hx⟩|⟨e,he⟩
  · have hsol : solution s π u x := fun _ =>
      ⟨E.keep,(E.excluded (u.rows hu)).trans_le R.center.admitted,hx⟩
    exact R.work.finish B R.valid R.swept R.center.drift hsol
  have hcache : f.cache ≠ none :=
    fun h => ha (Refresh.starts _ _ _ _ _ _ (R.work.watch.mp h))
  refine ⟨_,testAgain.swept e b E f hu K R.center.checked R.center.legal R.work.stage
    R.running he R.swept R.center.drift ?_⟩
  intro l hl hp
  have h := testAgain.swept_saved e b E f hu K R.center.checked R.work.stage R.work.remembered
    R.work.uniform R.work.ready l hl hp
  exact R.updated (d := f.afterTest π b u.data.past.time (u.rows hu) E K R.center.checked)
    rfl rfl rfl hcache h.stage h.remembered h.uniform h.ready h.paid h.previous
    (L.preserve known rfl rfl rfl rfl rfl rfl (fun _ => id) h.paid h.previous)

end Station

def Inventory.Physical (L : Inventory T G ι C) (M : FiniteMenu.Global n) (B : Type)
    [Fintype B] (π : Input n ι) (hn : 2 ≤ n) :=
  ∀ {t u hu b} {g : Ground n} {E : Epoch g ι} {f : File s G ι C g} {K}
    (R : Station L M π hn t u hu b E f K),
    (Refresh.active π b u.data.past.time (u.rows hu) E f →
      ∃ p : Refresh.CachePlan ι B M (C g), R.bought p) ∧
    (¬Refresh.active π b u.data.past.time (u.rows hu) E f →
      R.current ∧ Station.decision M B π u hu E)

theorem Station.route (R : Station L M π hn t u hu b E f K)
    (p : L.Physical M B π hn) : HasRoute B M.observation (L.task M π hn) π M.target u hu := by
  by_cases ha : Refresh.active π b u.data.past.time (u.rows hu) E f
  · obtain ⟨_,hp⟩ := (p R).1 ha
    exact R.buy ha hp
  · obtain ⟨h,h'⟩ := (p R).2 ha
    exact R.observe ha h h'

end
end SFM.Prior.Control
