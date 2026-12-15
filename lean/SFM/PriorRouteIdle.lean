module

public import SFM.PriorRoute

/-!
# Local accounting for steps that do not start work

The ordinary controller may continue to check the public constraints,
freeze a stable restriction, or finish. None of these operations changes
the registers of an active epoch. A departing work node supplies a
specific expiration cause whenever another epoch can follow.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Scale}
  {G : Grid s n} {C : Ground n → Type} {g : Ground n}

variable {I J B : Type} [Fintype I] [Fintype B]
    {M : Kernels.Menu (SetAt n) I J} {K : Finset (Kernels.Form (SetAt n))}
    {A : Task T ι (File s G ι C)} {π : Input n ι} {t : ℕ}
    {u : Desk T G ι C} {hu : u.positive}
    {q : Proposal T ι B (File s G ι C) M}


namespace Route

theorem idle (hc : Correct (A.review s π) s π u hu q)
    (hd : (File.view G ι C).Free u)
    (hf : FilterAccess.Blank q) (hm : ¬ q.marking)
    (hz : q.installed = 0 ∧ q.reset = 0)
    (hr : Restart (File.records G ι C) π u hu q)
    (he : ∀ l, q.supports π u l → FilterAccess.Idle (q.finish π u l)) :
    Route A π K u hu q where
  correct := hc
  counts := ⟨fun _ => ⟨hz.1.le,hz.2.le⟩,fun h => (hm h).elim,
    fun g _ l hv E d => fun eq => (he l hv g _ E d eq).elim,
    fun g b _ _ _ l hv E d => fun eq => (he l hv g b E d eq).elim⟩
  restart := hr
  graph := FilterAccess.inactive hf hd he
  stable h := (hf.1 h).elim
  quiet _ h := (hf.2.2 h).elim

theorem idle_jump {a : Stage ι (File s G ι C)}
    (hc : Correct (A.review s π) s π u hu (jump (M := M) (B := B) u a))
    (hd : FilterAccess.Idle u) (he : ¬enabled u)
    (hn : ∀ g b E d, a ≠ .work g b E d) :
    Route A π K u hu (jump (M := M) (B := B) u a) := by
  refine idle hc hd.free ⟨id,rfl,id⟩ id ⟨rfl,rfl⟩ (Restart.disabled he) ?_
  intro l hl g b E d h
  exact hn g b E d (((silent u a).update hu hl).stage.symm.trans h)

theorem identify (hi : (A.review s π).invariant s π t u) (hu : u.positive)
    (ha : member u g) (hf : (File.view G ι C).Free u) (m : Ground.Move g)
    (hd : distance (u.rows hu) (target π) (g.origin m.first) (g.origin m.second)
      < s.p (-32000032)) :
    Route A π K u hu (Control.identify (M := M) (B := B) π u m) := by
  refine idle (contract hi hu ha m hd) hf ⟨id,rfl,id⟩ id ⟨rfl,rfl⟩ ?_ ?_
  · intro l hl he _
    rcases ha with h|⟨b,E,d,h⟩
    · simp [enabled,h] at he
    · exact .inr ⟨trivial,g,b,E,d,h,.inl trivial⟩
  · intro l hl k b E d h
    rcases examine.next hu hl with ⟨_,he,_⟩|⟨_,he⟩ <;> cases he.symm.trans h

end Route

theorem open_step (hi : (A.review s π).invariant s π t u) (hu : u.positive)
    (h : u.data.stage = .openGround g) : HasRoute B M A π K u hu := by
  have hd : FilterAccess.Idle u := fun _ _ _ _ eq => by cases h.symm.trans eq
  have he : ¬enabled u := by simp [enabled,h]
  by_cases hg : g.size = 0
  · exact ⟨_,Route.idle_jump (fixed hi hu h hg) hd he (fun _ _ _ _ eq => by cases eq)⟩
  rcases g.ordinary (u.rows hu) (target π) s with hsep|⟨m,hm⟩
  · by_cases ha : Task.flags s π u
    · refine ⟨_,Route.idle (survey hi hu h ha) hd.free ⟨id,rfl,id⟩ id ⟨rfl,rfl⟩
        (Restart.disabled he) ?_⟩
      intro l hl k b E d h'
      rcases examine.next hu hl with ⟨_,hv,_⟩|⟨_,hv⟩ <;> cases hv.symm.trans h'
    · exact ⟨_,Route.idle_jump (enter hi hu h ⟨Nat.pos_of_ne_zero hg,ha,fun _ => hsep⟩)
        hd he (fun _ _ _ _ eq => by cases eq)⟩
  · exact ⟨_,Route.identify hi hu (.inl h) hd.free m hm⟩

theorem stop_step (hi : (A.review s π).invariant s π t u) (hu : u.positive)
    (ht : stopped u) : HasRoute B M A π K u hu := by
  have hd : FilterAccess.Idle u := by
    intro _ _ _ _ eq
    simp [stopped,eq] at ht
  exact ⟨_,Route.idle_jump (absorb hi hu ht) hd
    (Legal.no_tag s π u hi.1.2.1 (.inl ht)) hd⟩

end
end SFM.Prior.Control
