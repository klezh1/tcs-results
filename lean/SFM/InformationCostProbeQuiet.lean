module

public import SFM.PriorFile

/-!
# The first quiet decision is a zero-query public step

The forecast and the stored active event refer to the same ordinary
posterior. Updating the event cannot change the paid addresses or
weight vector. The sampling phase ends and the administrative rank
falls before starting the graph cleanup.
-/

@[expose] public section
namespace SFM.Prior.Control.Probe
open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T t : ℕ} {ι : Type} [Fintype ι] {s : Scale}
    {G : Grid s n} {C : Ground n → Type} {g : Ground n}
    {I J B : Type} [Fintype B] {M : Kernels.Menu (SetAt n) I J}
    {π : Input n ι} {u : Desk T G ι C} {b : ℕ} {E : Epoch g ι}
    {f : File s G ι C g} {D : Task T ι (File s G ι C)}

def stage (π : Input n ι) (hu : u.positive) (b : ℕ) (E : Epoch g ι)
    (f : File s G ι C g) (loss : ι → Prop) : Stage ι (File s G ι C) :=
  .work g b (E.shrink (fun i => ¬loss i)) (f.quiet π b u.data.past.time (u.rows hu))

def first (M : Kernels.Menu (SetAt n) I J) (B : Type) [Fintype B]
    (π : Input n ι) (hu : u.positive) (b : ℕ) (E : Epoch g ι)
    (f : File s G ι C g) (loss : ι → Prop) : Proposal T ι B (File s G ι C) M :=
  {jump u (stage π hu b E f loss) with first := True, forecast := loss}

variable {hu : u.positive} {loss : ι → Prop}
local notation "q₀" => first M B π hu b E f loss

theorem first_silent : Silent u (stage π hu b E f loss) q₀ :=
  ⟨rfl,⟨rfl,rfl,rfl⟩,id,fun _ _ => id⟩

theorem lower (hn : 2 ≤ n) (hv : u.data.stage = .work g b E f)
    (hp : f.pending) {v : Desk T G ι C} (h : v.data.stage = stage π hu b E f loss)
    (hv' : v.positive) : priority π v < priority π u := by
  unfold priority
  rw [dite_eq_left hu,dite_eq_left hv',hv,h,stage]
  have hm : ¬(f.quiet π b u.data.past.time (u.rows hu)).pending :=
    by simp [File.pending,File.quiet]
  simp only [ite_eq_left hp,ite_eq_right hm]
  exact FilterSweep.Control.height_le _ _ _ _ _ hn

variable [Fintype I]

theorem first_correct (hi : (D.review s π).invariant s π t u)
    (hk : D.key = priority π) (h : u.data.stage = .work g b E f) (hp : f.pending)
    (record : ∀ l, (q₀).supports π u l →
      Unchanged u ((q₀).finish π u l) (stage π hu b E f loss) →
      D.record ((q₀).finish π u l)) :
    Correct (D.review s π) s π u hu q₀ := by
  have hs : Silent u (stage π hu b E f loss) q₀ := first_silent
  have he := (hi.1.2.1.work _ _ _ _ h).2.2
  refine store_work hi hu h hs id (E.shrink_valid _ he _) (fun _ h' => h'.1)
    (hk.symm ▸ priority_le π u D.hn) ?_
  intro l hl hv
  exact ⟨record l hl hv,by rw [hk]; exact lower D.hn h hp hv.stage hl.2⟩

variable {forecast : Desk T G ι C → ι → Prop}

omit [Fintype I] in
theorem first_filter (h : u.data.stage = .work g b E f) (hp : f.pending)
    (he : forecast u = loss) :
    (File.view G ι C).Local s π forecast u hu q₀ := by
  subst loss
  exact FilterAccess.first h (by simp [File.view,File.due,show f.phase = _ from hp])
    id rfl trivial hp (d' := f.quiet π b u.data.past.time (u.rows hu))
    (by simp [File.view,File.quiet,File.pending]) rfl rfl first_silent

omit [Fintype I] in
theorem first_registers (h : u.data.stage = .work g b E f) :
    Instructions (File.records G ι C) π u hu q₀ := by
  refine ⟨fun _ => ⟨le_rfl,le_rfl⟩,fun hh => False.elim hh,?_,?_⟩
  · intro g' he
    cases h.symm.trans he
  intro g' b' E' d' he l hl F' w hw
  cases h.symm.trans he
  have hv := (first_silent.update hu hl).stage
  unfold stage at hv
  cases hv.symm.trans hw
  rw [Registers.after_plain _ _ _ _ _ _ (marking := (q₀).marking) id]
  rfl

end
end SFM.Prior.Control.Probe
