module
public import SFM.FilterPrimaryScore

/-!
# A single measured primary winner throughout the retained support

One row suffices to obtain the public index. Every other row with the
same observed signs certifies the very same index by determinism of
the finite-menu selector.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design.Launch
open Finset CenterUpdate RelativeGain BaseField BaseField.Windows FilterMesh FilterPilot
open Widths FiniteMenu FiniteMenu.Catalogue InformationCost
open scoped Classical
noncomputable section

variable {V Ω σ κ α β : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d A L K : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] {R : Design H k n d} {P : H.Active α}
  [LinearOrder β] {r : α ↪ β}
  {ν : SlabSlack.Law Ω} {f : Ω → Finset (Fin n) → ℝ}
  {l : List (Finset (Fin n))} {ρ : RestrictionAudit.Labels (Fin n) α}
  {M : Global n} {D : Site ν f M.target l ρ P.layout}
  {U : D.Measurements r (scale P k)} {w : Window V d}
  (T : R.Launch P U w L K) (x : Region (width w.1) w.2 P.layout.q)
  (hA : 0 < A) (i : Fin K)
  (Y : ∀ a, (R.primaryScene P w.1 x hA (T.word i a)).Design (block P.layout (width w.1) w.2))
  (τ : Instruction α P.Index → ℝ) {m : List (Addr n)}

variable {T x hA i Y τ} (S : T.Scores x hA i Y τ m)
  (h : Large s n) (hv : Fintype.card V ≤ n+2) (hs : Fintype.card α ≤ n)
  (hb : ∀ a, T.accepted i a = true →
    (Y a).Built (R.primaryScene P w.1 x hA (T.word i a)).mainWitness
      (prior P.layout (width w.1) w.2))
  (hl : l ⊆ m)

include h hv hs hb hl in
theorem Scores.picked (o : Ω) (ho : o ∈ ν.support) (hf : ¬ T.failure x A i o)
    (ht : ∀ a, T.accepted i a = true → (Y a).good (U.frame.V o).f τ) :
    ∃ a, S.pick (FiniteMenu.observe M.target (f o) m) = some a ∧
      ∃ ha : T.accepted i a = true,
        (1:ℝ) / 2 ^ (T.offer ha).depth * ((Y a).M (U.frame.V o).f
          (prior P.layout (width w.1) w.2) τ + (Y a).L (U.frame.V o).f τ / (A:ℝ)^2) ≤
        8 * sparseRate n * R.primaryBudget P w.1 w.2 (U.frame.V o).f := by
  have he (a : Fin L)
      (ha : (T.setup.inspect (T.draw.codes.decode i a)
        (FiniteMenu.observe M.target (f o) l)).1 = true) : T.accepted i a = true := by
    rw [accepted,D.reply.same o ho]
    exact ha
  obtain ⟨a,hp,ha,hw,_⟩ := (T.ready o ho).choose (T.quality hA x o ho) i
    (T.success x i o ho hf) (sparseRate_nn n) hl S.vector
    (fun a h' => S.paid a (he a h')) (fun a h' =>
      S.charge h hv hs a (he a h') (hb a (he a h')) o ho (ht a (he a h')))
  have hacc := (T.informed i a o ho).mpr ha
  refine ⟨a,hp,hacc,?_⟩
  rw [T.probability hacc o ho,← S.eq a hacc o ho]
  exact hw.trans_eq (by ring)

include h hv hs hb hl in
theorem Scores.common (π : Kernels.Menu.Signs M.I)
    (hm : ∀ o ∈ U.frame.ν.support, π = FiniteMenu.observe M.target (f o) m)
    (hf : ∀ o ∈ U.frame.ν.support, ¬ T.failure x A i o)
    (ht : ∀ o ∈ U.frame.ν.support, ∀ a, T.accepted i a = true → (Y a).good (U.frame.V o).f τ) :
    ∃ a, S.pick π = some a ∧ ∃ ha : T.accepted i a = true, ∀ o ∈ U.frame.ν.support,
      (1:ℝ) / 2 ^ (T.offer ha).depth * ((Y a).M (U.frame.V o).f
        (prior P.layout (width w.1) w.2) τ + (Y a).L (U.frame.V o).f τ / (A:ℝ)^2) ≤
      8 * sparseRate n * R.primaryBudget P w.1 w.2 (U.frame.V o).f := by
  have hall (o : Ω) (ho : o ∈ ν.support) :=
    S.picked h hv hs hb hl o ho (hf o ho) (ht o ho)
  obtain ⟨o,ho⟩ := RelativeGain.Rows.nonempty ν
  obtain ⟨a,hp,ha,_⟩ := hall o ho
  rw [← hm o ho] at hp
  refine ⟨a,hp,ha,?_⟩
  intro u hu
  obtain ⟨b,hb,_,hw⟩ := hall u hu
  rw [← hm u hu,hp] at hb
  cases Option.some.inj hb
  exact hw

end
end SFM.LiveProgress.Reset.Design.Launch
