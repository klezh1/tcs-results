module

public import SFM.FilterMeshIntegral
public import SFM.FilterMeshPaid
public import SFM.FiniteMenuStockSize
public import SFM.FiniteMenuPaid

/-!
# The public primary integral uses measured, supported forms

The common dyadic step fits in the coefficient stock. Each directional
sum uses at most the number of mesh ticks and only the primary addresses
from the deterministic purchase.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate RelativeGain BaseField BaseField.Windows
open Folds Widths FilterMesh
open scoped Classical
noncomputable section

variable {V Ω σ κ α β : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  [LinearOrder β] {r : α ↪ β}
  {ν : SlabSlack.Law Ω} {f : Ω → Finset (Fin n) → ℝ}
  {l : List (Finset (Fin n))} {ρ : RestrictionAudit.Labels (Fin n) α}
  {M : FiniteMenu.Global n} {D : Site ν f M.target l ρ P.layout}
  (U : D.Measurements r (scale P k))

abbrev mesh_form (ρ : RestrictionAudit.Labels (Fin n) α)
    (v : Direction (Fintype.card V) d) :=
  Repair.meshTotal P.layout.q (pull R.bank (plateau d) (lift P) v)
    (Masks.project ρ P.layout.A) (-4) (step d) (ticks d)

include R in
theorem mesh_ceiling : ticks d ≤ FiniteMenu.Parameters.ceiling n := by
  have hn : 0 < n := Nat.cast_pos (α := ℝ) |>.mp
    (zero_lt_one.trans_le (s.one_le.trans_eq R.size))
  refine (ticks_le R.size R.tick).trans ((Nat.pow_le_pow_right hn (by decide : 2 ≤ 64)).trans ?_)
  unfold FiniteMenu.Parameters.ceiling
  omega

include R in
theorem mesh_listed (hM : M.Sized) : FiniteMenu.Listed M.numbers (step d) := by
  have h : d+1 ≤ FiniteMenu.Parameters.ceiling n :=
    (show d+1 ≤ d+3 by omega).trans ((Nat.lt_two_pow_self (n := d+3)).le.trans
      ((depth_le d).trans R.mesh_ceiling))
  refine ⟨_,hM.dyad h,?_⟩
  rw [FiniteMenu.Trial.dyadic,step,Repair.Dyadic.unit,Repair.Dyadic.size]
  push_cast
  rw [pow_succ,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]
  ring

theorem mesh_paid (hM : M.Sized) (hp : R.primary_paid P ρ l)
    (v : Direction (Fintype.card V) d) :
    Reply.Paid (ν := ν) (f := f) (l := l) M.measured
      (fun o => (R.mesh_form P ρ v).eval (f o)) := by
  have ht := R.mesh_ceiling.trans hM.extent
  exact ⟨_, M.profiles (by omega : 1 ≤ 2*M.bound + 1)
    (ht.trans (Nat.le_succ _)) (Repair.meshTotal_mem _ _ _ _ _ _),
    Repair.meshTotal_paid _ _ _ _ _ _ (hp v), fun _ _ => rfl⟩

end
end SFM.LiveProgress.Reset.Design
