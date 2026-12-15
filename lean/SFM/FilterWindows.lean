module

public import SFM.FilterTrees
public import SFM.BaseFieldMeasured

/-!
# The actual split at the smallest primary windows

A surviving public slab is isolated by more than twice the cutoff in
the rounded order. Omit the short enlargements containing one of its
centers. On the complementary enlargements, every primary side has the
retained tree bound.
-/

@[expose] public section
namespace SFM.CenterUpdate.Current.Active
open Finset Budget LiveProgress PressureAssembly BaseField.Windows
open scoped Classical
noncomputable section

variable {V Ω σ κ α β W γ : Type*} [Fintype V] [Fintype Ω] [Fintype κ] {s : Scale}
    {H : Current s V Ω σ κ} [Fintype α] [DecidableEq α]
    (P : H.Active α)

def omitted (h : ℝ) (j : ℤ) :=
  h < s.p (-32000000) ∧ ∃ z : H.Survivor, BaseField.Windows.inside h j (H.center z)

theorem isolated (z : H.Survivor) :
    Isolated P.layout.q (Competitor.preceding P.layout z) (Competitor.including P.layout z)
      (H.center z) (2*s.p (-32000000)) := by
  have hw := s.step_le (show (-32000000 : ℤ) < -31999680 by decide)
  have hs := s.mono (show (-32000383 : ℤ) ≤ -32000000 by decide)
  constructor
  · intro i hi
    change H.center z + 2*s.p (-32000000) ≤ H.q (P.mark i)
    have ha := H.above z.property ((H.sides z.property _).1.mp ((P.start_iff z i).mp hi))
    linarith only [hw,hs,ha.2.1,(H.intervals.mid_inside z).2,
      (abs_sub_le_iff.mp (H.rounded (P.mark i))).2,(abs_sub_le_iff.mp (H.center_rounded z)).1,
      s.nn (-32000000)]
  · intro i hi hp
    exact (H.tag_position ((P.in_slab z i).mp ⟨hi,hp⟩)).2.1
  · intro i hi
    change H.q (P.mark i) ≤ H.center z - 2*s.p (-32000000)
    have hh := lt_of_not_ge (mt (P.stop_iff z i).mpr hi)
    have ha := H.below z.property ((H.sides z.property _).2.1.mp hh)
    linarith only [hw,hs,ha.2.1,(H.intervals.mid_inside z).1,
      (abs_sub_le_iff.mp (H.rounded (P.mark i))).1,(abs_sub_le_iff.mp (H.center_rounded z)).2,
      s.nn (-32000000)]

theorem omitted_short {j : ℤ} {h : ℝ} {grid : Finset ℝ}
    (hm : omitted (H := H) h j) (hl : BaseField.Windows.lo h j ∈ grid)
    (hu : BaseField.Windows.hi h j ∈ grid) :
    Short P.layout (fun z => H.center z) (s.p (-32000000)) (2*s.p (-32000000)) grid j h := by
  obtain ⟨hn,z,hz⟩ := hm
  exact ⟨hn.le,hl,hu,z,hz,P.isolated z⟩

variable [Fintype σ] [LinearOrder β] [Fintype W]
    {P} {r : α ↪ β} {t : Slab.Scale P.Index}
    {A : Frame P.layout r t Ω} (R : P.OnRows A)
    (B : A.Windows W) (h : A.Positive) (L : Side α P.Index W γ)
    {height : ℝ} (index : W → ℤ)

include R in
theorem OnRows.kept
    (hl : ∀ k u, ∀ i ∈ L.atoms u k, BaseField.Windows.inside height (index k) (P.layout.q i))
    (hk : ∀ k, ¬omitted (H := H) height (index k)) :
    BaseField.RetainedTrees s (B.tables h) L P.layout.leader A.distance height := by
  apply R.without_slab B h L
  intro hh k u i hi z hz
  have he : P.layout.q i = H.center z := (H.tag_position (P.in_list.mp hz)).2.1
  exact hk k ⟨hh,z,he ▸ hl k u i hi⟩

end
end SFM.CenterUpdate.Current.Active
