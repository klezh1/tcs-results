module

public import SFM.PriorRecord

/-!
# Initialization and persistence of the work record

The first paid receipt certifies the frozen law. During a deterministic
update the remembered exclusions are renewed, including any new losses
created at the old boundary, before looking up the next retained set.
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

theorem Installation.begin_work (J : Installation (L.task M π hn) s π t u g)
    (hu : u.positive) (B : Type) [Fintype B] :
    HasRoute B M.observation (L.task M π hn) π M.target u hu := by
  apply J.hasRoute hu M B
  intro l R r h
  let v := (J.desk hu M B).finish π u l
  let f := File.start G C g (u.rows hu) R
  refine Work.record (u := v) (b := t) (E := Epoch.start g ι) (f := f) (L := L) (M := M)
    (π := π) ⟨h.stage,J.remembered hu M B l R r h,h.uniform,?_,
      J.file_certified hu M B l R r h,J.stable.calibrated hu,?_,File.Screened.init rfl,
      fun _ => ⟨rfl,rfl⟩,(fun h => nomatch h),fun _ => h.credit,?_,L.empty _ _ _ _ rfl,(fun _ h => nomatch h),(fun _ h => nomatch h)⟩
  · exact Registers.ready_start (target π) t _ (J.checked G hu)
  · exact fun i hi => (u.support hu i).mpr (h.previous i hi)
  · exact iff_of_true rfl rfl

theorem size_or_same {A B C : Ground n} (h : A = B ∨ A.size < B.size)
    (h' : B = C ∨ B.size < C.size) : A = C ∨ A.size < C.size := by
  rcases h with rfl | h
  · exact h'
  rcases h' with rfl | h'
  · exact .inr h
  exact .inr (h.trans h')

namespace Work

variable (w : Work L M π u b E f)
include w

theorem passive (hu : u.positive) {q : Proposal T ι B (File s G ι C) M.observation}
    {l : Tape M.I B} (hl : q.supports π u l)
    (hd : Unchanged u (q.finish π u l) (.work g b E' d))
    (hk : ∀ i, E'.keep i → E.keep i)
    (hg : E'.live = E.live ∨ E'.live.size < E.live.size)
    (hr : d.registers = f.registers.ordinary (target π) b u.data.past.time (u.rows hu))
    (hw : d.widths = f.widths) (hc : d.cache = f.cache)
    (he : d.Screened π b E') (hp : ¬d.pending)
    (hf : d.due → ∀ hv : (q.finish π u l).positive,
      g.Separated (distance ((q.finish π u l).rows hv) (target π)) (s.p (-32000032)) ∧
      ¬d.registers.aged (target π) ((q.finish π u l).rows hv)) :
    Work L M π (q.finish π u l) b E' d := by
  have hμ : d.prior = f.prior := by rw [File.prior,hr]; rfl
  have hpast := w.remembered.advance (π := π) (l := l) (q := q)
    (stay_work (leaving := fun _ => False) w.stage id hd.stage hk)
  have hv := q.prior_row π u l
  refine ⟨hd.stage,hpast,q.uniform π u l w.uniform,?_,w.checked.after q l hμ hw,?_,?_,he,
    fun h => (hp h).elim,hf,?_,?_,?_,?_,?_⟩
  · rw [hr]
    exact f.registers.ready_ordinary _ _ w.ready (q.later π u l hl)
  · rw [hμ]
    exact w.calibrated
  · rw [hμ]
    exact fun i hi => w.supported i (hv i hi)
  · rw [hc,hd.paid,hd.posted_eq]
    exact w.credit
  · rw [hc,hr]
    exact w.watch
  · refine L.preserve w.known hc hw hμ ?_ ?_ ?_ hk (q.paid_subset π u l) hv <;> rw [hr] <;> rfl
  · intro W hW
    rw [hr] at hW
    exact size_or_same hg (w.nested W hW)
  · intro Y hY
    rw [hr] at hY
    exact size_or_same hg (w.recent Y hY)

end Work
end
end SFM.Prior.Control
