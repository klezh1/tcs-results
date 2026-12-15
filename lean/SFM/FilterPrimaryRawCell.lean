module
public import SFM.FilterPrimaryRaw

/-!
# A measurement witness for the winning entry of an old cell

A lookup may have been reconstructed from another projection. This
argument uses only its anchored coverage and simultaneous accuracy.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design.Pilots
open Finset CenterUpdate RelativeGain BaseField BaseField.Windows FilterMesh FilterPilot
open Widths FiniteMenu FiniteMenu.Catalogue InformationCost
open scoped Classical
noncomputable section

variable {V Ω σ κ α β W : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d A : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] {R : Design H k n d} {P : H.Active α}
  [LinearOrder β] {r : α ↪ β}
  {ν : SlabSlack.Law Ω} {f : Ω → Finset (Fin n) → ℝ}
  {l : List (Finset (Fin n))} {ρ : RestrictionAudit.Labels (Fin n) α}
  {M : Global n} {D : Site ν f M.target l ρ P.layout}
  {U : D.Measurements r (scale P k)}
  (B : R.PrimaryPilots P U) (hA : 0 < A) (i : R.CellSet P U → Fin M.letters)
  (hs : Fintype.card α ≤ n) (changed : R.CellSet P U → Prop)
open InternalPrice RestrictionAudit

variable {μ : SlabSlack.Law Ω} {paid q : List (Addr n)} (a : R.CellSet P U)
  (Wk : Install.Lookup P.layout.A (expand ρ) (B.localActs hA i hs a) q)

theorem winner (h : Large s n) (hv : Fintype.card V ≤ n+2)
    (ha : Listed M.numbers ((A:ℝ)^2))
    (hr : μ.support ⊆ ν.support) (hl : l ⊆ paid) (hm : paid ⊆ q)
    (hf : ∀ o ∈ μ.support, ¬ (B.batch hA).bad i o)
    (read : B.Receipt hA i hs a paid)
    (rp : Reply μ f M.target q)
    (ht : ∀ o ∈ μ.support, ∀ I : Instruction α P.Index, I.anchor ∈ B.localActs hA i hs a →
      I.cost P.layout.A (table ρ (f o)) (Wk.phase I) ≤ I.target P.layout.A (table ρ (f o))) :
    ∃ j, ∃ acc : (B.trial a).accepted (i a) j = true,
      Nonempty ((B.design hA i hs a j).Measured
        (prior P.layout (width a.val.1) a.val.2) (expand ρ) M q Wk.phase) ∧
      ∀ o ∈ μ.support, (1:ℝ)/2^((B.trial a).rawOffer acc).depth *
        ((B.design hA i hs a j).M (table ρ (f o))
          (prior P.layout (width a.val.1) a.val.2) Wk.phase +
        (B.design hA i hs a j).L (table ρ (f o)) Wk.phase / (A:ℝ)^2) ≤
      8 * sparseRate n * R.primaryBudget P a.val.1 a.val.2 (table ρ (f o)) := by
  have part (j) : (B.design hA i hs a j).acts ⊆ B.localActs hA i hs a :=
    (Install.sublist (B.acts hA i hs a) j).subset
  have measured (j) (hj : (B.trial a).accepted (i a) j = true) :
      Nonempty ((B.design hA i hs a j).Measured
        (prior P.layout (width a.val.1) a.val.2) (expand ρ) M q Wk.phase) := by
    apply read j hj _ hm
    intro I hI
    apply Wk.paid
    obtain ⟨J,hJ,rfl⟩ := List.mem_map.mp hI
    rw [Instruction.anchor_anchor]
    exact part j (List.mem_map_of_mem hJ)
  obtain ⟨j,hj,cost⟩ := (B.trial a).raw (B.x a) hA (i a)
    (B.design hA i hs a) Wk hr h hv hs ha (fun j =>
      R.primary_built P a.val.1 (B.x a) hA ((B.trial a).word (i a) j) hs)
    part measured (fun _ hx => hm (hl hx)) rp (fun o ho => B.safe (hf o ho) a) ht
  exact ⟨j,hj,measured j hj,cost⟩

end
end SFM.LiveProgress.Reset.Design.Pilots
