module

public import SFM.BaseFieldLive
public import SFM.CenterUpdateFrame

/-!
# Retained trees on measured lists

The tree is the connected component already used for grouping at the
active visit. At small heights a list avoiding the surviving slabs has
singleton atoms. More generally one may use equality of the measured
bits at every retained row.
-/

@[expose] public section
namespace SFM.CenterUpdate.Current.Active.OnRows
open Finset Budget LiveProgress PressureAssembly
open scoped Classical
noncomputable section

variable {V Ω σ κ α β W γ : Type*} [Fintype V] [Fintype Ω] [Fintype κ] {s : Scale}
    {H : Current s V Ω σ κ} [Fintype α] [DecidableEq α] [Fintype σ] [LinearOrder β]
    {P : H.Active α} {r : α ↪ β} {t : Slab.Scale P.Index}
    {A : Frame P.layout r t Ω} (R : P.OnRows A)
include R

theorem tree (i : P.Index) :
    Probe.TreeBound (P.layout.A i) (P.layout.leader i) A.distance (s.p (-31647999)) := by
  obtain ⟨hi,edges,hc,hb⟩ := P.tree_bound i
  refine ⟨hi,edges,hc,?_⟩
  simp only [Frame.distance,R.distance]
  refine hb.trans ?_
  linarith only [s.nn (-31648000),s.step_le (show (-31648000 : ℤ) < -31647999 by decide)]

variable [Fintype W] (B : A.Windows W) (h : A.Positive)
    (L : Side α P.Index W γ) {height : ℝ}

theorem retained (hsmall : height < s.p (-32000000) →
    ∀ k u, ∀ i ∈ L.atoms u k, ∀ x ∈ P.layout.A i, A.distance (P.layout.leader i) x = 0) :
    BaseField.RetainedTrees s (B.tables h) L P.layout.leader A.distance height := by
  intro k u i hi
  rcases lt_or_ge height (s.p (-32000000)) with hh|hh
  · exact .inl (hsmall hh k u i hi)
  · exact .inr ⟨hh,R.tree i⟩

theorem same_bits (hsmall : height < s.p (-32000000) →
    ∀ k u, ∀ i ∈ L.atoms u k, ∀ x ∈ P.layout.A i, ∀ o ∈ A.ν.support,
      H.now.X (P.vertex x) o = H.now.X (P.mark i) o) :
    BaseField.RetainedTrees s (B.tables h) L P.layout.leader A.distance height := by
  apply R.retained B h L
  intro hh k u i hi x hx
  rw [Frame.distance,SlabSlack.Law.mean]
  apply sum_eq_zero
  intro o ho
  have he := hsmall hh k u i hi x hx o ho
  change H.now.X (P.vertex x) o = H.now.X (P.vertex (P.layout.leader i)) o at he
  rw [Pressure.disagreement,R.bit _ o ho,R.bit _ o ho]
  cases hg : H.now.X (P.vertex (P.layout.leader i)) o <;> simp [Movement.flag,he,hg]

theorem without_slab (hsmall : height < s.p (-32000000) →
    ∀ k u, ∀ i ∈ L.atoms u k, ∀ z, i ∉ P.layout.atoms z) :
    BaseField.RetainedTrees s (B.tables h) L P.layout.leader A.distance height := by
  apply R.same_bits B h L
  intro hh k u i hi x hx _ _
  have ht : H.tag (P.mark i) = none := by
    cases he : H.tag (P.mark i) with
    | none => rfl
    | some z => exact (hsmall hh k u i hi ⟨z,(H.tag_eq.mp he).2⟩ (P.in_list.mpr he)).elim
  change x ∈ P.members i at hx
  rw [P.marked_none ht,mem_singleton] at hx
  subst x
  rfl

end
end SFM.CenterUpdate.Current.Active.OnRows
