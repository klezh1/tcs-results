module

public import SFM.FrozenBankCompatible

/-!
# Persistence of omitted primary windows

A nonempty narrow window containing a surviving slab center has
every one of its local representatives in that slab. A representative
outside the exposed set keeps its tag, so this omission cannot turn
into a newly required measurement at a clean reset.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Projection
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch
open BaseField BaseField.Windows
open scoped Classical
noncomputable section

variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Budget.Scale} {n m : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T R' T' : E.Row}
    {Z Z' : Finset (Index m)} {W : E.Watch R T Z} {Y : E.Watch R' T' Z'}
    {g g' : Ground m} (J : Projection W g)
    (h : ℝ) (j : ℤ)

local notation "Slice" => Segment J (lo h j - h/4) (hi h j + h/4)

private theorem in_slot {i : Type} {f : i → ℝ} {P U : Finset i} {x d : ℝ} {v : i}
    (A : Isolated f P U x (2*d)) (hh : h < d) (hd : 0 ≤ d)
    (hz : inside h j x) (hv : inside h j (f v)) : v ∈ U ∧ v ∉ P := by
  have len : hi h j = lo h j + h := by unfold hi lo; ring
  constructor
  · by_contra he
    linarith only [len,hv.1,hz.2,hh,A.afterSlab v he,hd]
  · intro he
    linarith only [len,hv.2,hz.1,hh,A.before v he,hd]

theorem omitted_tag (i : Slice) (hh : h < s.p (-32000000)) (z : W.current.Survivor)
    (hz : inside h j (W.current.center z)) :
    W.current.tag (.inr (J.delegate i)) = some z.val := by
  have hp : inside h j (J.active.layout.q i) := i.property
  exact (J.active.in_slab z i).mp (in_slot h j (J.active.isolated z) hh (s.nn _) hz hp)

private theorem center_normal (W : E.Watch R T Z) (z : E.SlabIndex) :
    W.current.center z = (CenterUpdate.Host.Epoch.round s).toReal (E.line.intervals.mid z) := rfl

private theorem tag_normal (W : E.Watch R T Z) (i : Index m) :
    W.current.tag i = E.line.intervals.tag Z (s.p (-31360000)) i := rfl

private theorem same_center (W : E.Watch R T Z) (Y : E.Watch R' T' Z') (z : E.SlabIndex) :
    W.current.center z = Y.current.center z :=
  (center_normal W z).trans (center_normal Y z).symm

private theorem move_omission {V σ κ : Type} [Fintype V] [Fintype κ]
    (H H' : Current s V Ω σ κ) (x : V)
    (ht : H.tag x = H'.tag x) (he : ∀ z, H.center z = H'.center z)
    (tagged : h < s.p (-32000000) → ∀ z : H.Survivor,
      inside h j (H.center z) → H.tag x = some z.val) :
    Current.Active.omitted (H := H) h j → Current.Active.omitted (H := H') h j := by
  rintro ⟨hh,z,hz⟩
  have hs : H'.safe z.val := (H'.tag_eq.mp (ht.symm.trans (tagged hh z hz))).2
  exact ⟨hh,⟨z.val,hs⟩,(congrArg (inside h j) (he z.val)).mp hz⟩

theorem omitted_reset (J : Projection W g) (_J' : Projection Y g') (h : ℝ) (j : ℤ) (hZ : Z ⊆ Z') (hm : ∀ i : (Segment J (lo h j - h/4) (hi h j + h/4)), J.delegate i ∉ Y.moved) :
    Nonempty (Segment J (lo h j - h/4) (hi h j + h/4)) → Current.Active.omitted (H := W.current) h j →
      Current.Active.omitted (H := Y.current) h j := by
  intro hne
  let i := Classical.choice hne
  exact move_omission h j W.current Y.current (.inr (J.delegate i))
    (W.unexposed Y hZ (i := J.delegate i) (hm i)).2.1 (same_center W Y) (omitted_tag J h j i)

theorem omitted_quiet (J : Projection W g) (_J' : Projection Y g') (h : ℝ) (j : ℤ) (hZ : Z = Z') :
    Nonempty (Segment J (lo h j - h/4) (hi h j + h/4)) → Current.Active.omitted (H := W.current) h j →
      Current.Active.omitted (H := Y.current) h j := by
  intro hne
  let i := Classical.choice hne
  have ht : W.current.tag (.inr (J.delegate i)) = Y.current.tag (.inr (J.delegate i)) :=
    (tag_normal W _).trans ((congrArg (fun z => E.line.intervals.tag z (s.p (-31360000))
      (.inr (J.delegate i))) hZ).trans (tag_normal Y _).symm)
  exact move_omission h j W.current Y.current _ ht (same_center W Y) (omitted_tag J h j i)

end
end SFM.LiveProgress.Reset.Projection
