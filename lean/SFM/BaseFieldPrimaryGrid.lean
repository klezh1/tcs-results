module

public import SFM.BaseFieldRegime
public import SFM.LiveProgressPrimaryLaunch
public import SFM.FilterMeshIntegral

/-!
# Primary grid tests on the measured minor

The selected windows form a subset of the positive terms in the
integrated base charge. The comparison grid therefore needs no new
addresses and no new exponent.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate BaseField BaseField.Windows FilterMesh
open InformationCost RestrictionAudit
open scoped Classical
noncomputable section

variable {V Ω σ κ α β W : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] [Fintype W] (R : Design H k n d) (P : H.Active α)
  [LinearOrder β] {r : α ↪ β} (A : Frame P.layout r (scale P k) Ω)
  (Y : R.Plans P) (Q : Strips.Decisions A Y)
  (v : Direction (Fintype.card V) d) (index : W → CellIndex v)
  (Z : ∀ a, R.offerAt P A ⟨v,index a⟩)

theorem primary_range (hm : ∀ o ∈ A.ν.support, A.B o = R.total P A Y Q o)
    (hi : Parity (fun w => (index w).val)) (o : Ω) (ho : o ∈ A.ν.support) :
    let B := (R.field P A (fun w => ⟨v,index w⟩) Z).windows A
    0 ≤ B.weighted o ∧ B.weighted o ≤ s.n ^ 10 * A.θ o := by
  intro B
  have hz := Repair.Dyadic.unit_pos d
  have hf : Sparse.oracle A o ∅ = 0 := by
    simp [Sparse.oracle,Competitor.table,(A.V o).normalized]
  have hw : A.integral (R.base P) o =
      ∑ t : Window V d, piece P.layout.q (FilterMesh.grids (Fintype.card V) d)
        (Sparse.oracle A o) (pull R.bank (plateau d) (lift P)) t :=
    pull_total R.bank (lift P) H.q (plateau_pos _).le (plateau_lt _) hz hf
      (FilterMesh.grids (Fintype.card V) d) (R.mesh_grid P)
  have hv := Sparse.oracle_submodular A o
  let f : W → Window V d := fun w => ⟨v,index w⟩
  have hinj : Function.Injective f := fun _ _ e =>
    hi.inj (congrArg (fun w : Window V d => w.2.val) e)
  refine B.weight_range (width_floor R.tick v) ho ?_ ?_
  · rw [Frame.Windows.charge,BaseField.exposed_eq]
    exact sum_nonneg fun w _ => mul_nonneg
      (mul_nonneg (mul_nonneg zero_le_two (FilterMesh.width_pos _).le) (B.nn w))
      (R.field_mass P A f Z w o ho).le
  · refine le_trans ?_ (((R.profile P A Y Q hm).base_le ho).trans (A.exchange_le o ho))
    rw [hw, Frame.Windows.charge,BaseField.exposed_eq]
    exact sum_le_sum_of_injOn f hinj.injOn (subset_univ _)
      (fun w _ => ((R.field_chosen P A f Z w o ho).rounded hv).2)
      (fun _ _ _ => profile_nn hv _ _ _ _ _)

variable {ν : SlabSlack.Law Ω} {f : Ω → Finset (Fin n) → ℝ}
    {l : List (Finset (Fin n))} {ρ : RestrictionAudit.Labels (Fin n) α}
    {M : FiniteMenu.Global n} {D : Site ν f M.target l ρ P.layout}
    (U : D.Measurements r (scale P k))

theorem primary_grid (Y : R.Plans P) (Q : Strips.Decisions U.frame Y)
    (v : Direction (Fintype.card V) d) (index : W → CellIndex v)
    (Z : ∀ a, R.offerAt P U.frame ⟨v,index a⟩)
    (hm : ∀ o ∈ ν.support, U.frame.B o = R.total P U.frame Y Q o)
    (hi : Parity (fun w => (index w).val)) (hp : R.primary_paid P ρ l)
    (hw : Fintype.card W ≤ n) (hl : U.frame.PaidTerms M f l)
    (hM : M.Sized) (h : Large s n) :
    ((R.field P U.frame (fun w => ⟨v,index w⟩) Z).windows U.frame).Grid s := by
  let g : W → Window V d := fun w => ⟨v,index w⟩
  let F := R.field P U.frame g Z
  have hm' := R.primary_range P U.frame Y Q v index Z hm hi
  have hn := h.hn
  have hb : n^2 ≤ M.bound := hM.finite_power (by decide) (by omega)
  refine Frame.Windows.measured_grid _ R.size D.reply hl
    ((show 3 ≤ 16 by decide).trans hM.R) (c := 1) zero_lt_one M.listed_one
    (hw.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hb)) ?_
    (F.paid_mass M U (R.field_paid P U.frame g Z hp)) (fun o ho => (hm' o ho).1)
    (fun o ho => (hm' o ho).2)
  intro w
  obtain ⟨a,ha,he⟩ := F.dyadic M U.frame
    (fun u => (R.field_exponent P U.frame g Z u).trans hb) w
  exact ⟨a,ha,by rw [one_mul,he]⟩

end
end SFM.LiveProgress.Reset.Design

