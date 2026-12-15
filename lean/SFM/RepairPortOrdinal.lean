module

public import SFM.RepairPortWindow
public import SFM.CenterUpdateSliceValue

/-!
# The physical ordinal of a pilot survives every clean transition

The two local lists have equal length and equal ordinal names, including
inside ties. Cleanliness composes even if the intervening watch changed
the identities of the other active labels.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Projection
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch
open Repair Repair.Port BaseField.Windows
open scoped Classical
noncomputable section

variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Budget.Scale} {n m : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T R' T' R'' T'' : E.Row}
    {Z Z' Z'' : Finset (Index m)}
    {W : E.Watch R T Z} {Y : E.Watch R' T' Z'} {Y' : E.Watch R'' T'' Z''}
    {g g' g'' : Ground m} {J : Projection W g} {J' : Projection Y g'}
    {J'' : Projection Y' g''} {a b : ℝ}

theorem Clean.refl (J : Projection W g) (a b : ℝ) : Clean J J a b :=
  ⟨fun _ _ => ⟨rfl,rfl⟩,fun _ => Iff.rfl⟩

theorem Clean.trans (C : Clean J J' a b) (D : Clean J' J'' a b) : Clean J J'' a b where
  above i := (C.above i).trans (D.above i)
  same i h := by
    have hm : within a b (Y.current.q (.inr i)) := by
      rcases h with hi | hi
      · exact (C.same i (.inl hi)).1 ▸ hi
      · exact (D.same i (.inr hi)).1.symm ▸ hi
    exact ⟨(C.same i (.inr hm)).1.trans (D.same i (.inl hm)).1,
      (C.same i (.inr hm)).2.trans (D.same i (.inl hm)).2⟩

variable (h : ℝ) (j : ℤ)

abbrev windowNames (J : Projection W g) (h : ℝ) (j : ℤ) :=
  localList h j J.active.layout.q J.active.order

abbrev windowIso (J : Projection W g) (h : ℝ) (j : ℤ) :
    Fin (windowNames J h j).length ≃
    Segment J (BaseField.Windows.lo h j - h/4) (BaseField.Windows.hi h j + h/4) :=
  windowEquiv h j J.active.layout.q J.active.order J.active.all J.active.order_nodup

abbrev wire (J : Projection W g) (h : ℝ) (j : ℤ) (x : Region h j J.active.layout.q) :=
  window J.active.layout.A h j J.active.layout.q J.active.order
    J.active.all J.active.order_nodup x

theorem names_list (J : Projection W g) :
    (List.finRange (windowNames J h j).length).map (windowIso J h j) =
      sliceList J (BaseField.Windows.lo h j - h/4) (BaseField.Windows.hi h j + h/4) := by
  apply List.map_injective_iff.mpr
    (inclusion J (BaseField.Windows.lo h j - h/4) (BaseField.Windows.hi h j + h/4)).injective
  rw [List.map_map,sliceList_map]
  exact List.map_get_finRange (windowNames J h j)

theorem names_pointwise {X : Type} {k k' : ℕ} (hk : k = k') (f : Fin k → X)
    (g : Fin k' → X)
    (he : (List.finRange k).map f = (List.finRange k').map g) (i : Fin k) :
    f i = g (Fin.cast hk i) := by
  subst k'
  exact List.map_inj_left.mp he i (List.mem_finRange _)

namespace Clean
variable (C : Clean J J' (BaseField.Windows.lo h j - h/4) (BaseField.Windows.hi h j + h/4))

theorem ordinal_list :
    (List.finRange (windowNames J h j).length).map (C.localEquiv ∘ windowIso J h j) =
    (List.finRange (windowNames J' h j).length).map (windowIso J' h j) := by
  rw [← List.map_map,names_list,names_list,C.list_eq]

include C in
theorem window_size : (windowNames J h j).length = (windowNames J' h j).length := by
  simpa only [List.length_map,List.length_finRange] using congrArg List.length (C.ordinal_list h j)

theorem ordinal (i : Fin (windowNames J h j).length) :
    C.localEquiv (windowIso J h j i) =
      windowIso J' h j (Fin.cast (C.window_size h j) i) :=
  names_pointwise (C.window_size h j) _ _ (C.ordinal_list h j) i

theorem ordinal_q (i : Fin (windowNames J h j).length) :
    J.active.layout.q (windowIso J h j i) =
      J'.active.layout.q (windowIso J' h j (Fin.cast (C.window_size h j) i)) := by
  rw [← C.ordinal h j i]
  exact C.q_eq _

theorem ordinal_mark (i : Fin (windowNames J h j).length) :
    J.active.mark (windowIso J h j i) =
      J'.active.mark (windowIso J' h j (Fin.cast (C.window_size h j) i)) := by
  rw [← C.ordinal h j i]
  exact C.mark_eq _

end Clean
end
end SFM.LiveProgress.Reset.Projection
