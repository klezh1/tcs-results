module
public import SFM.SparseFundingScale

/-!
# Local budgets sum to the global exposure

Each fresh support contributes at most the whole sparse bank. The
common boost is paid once per integral, using the already controlled
auxiliary Lipschitz coordinates. Within a parity family no overlap
factor is needed, since the enlarged windows are disjoint.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate Sparse.Parity BaseField InformationCost
open scoped Classical
noncomputable section

variable {V Ω σ κ α β : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  [LinearOrder β] {r : α ↪ β} (A : Frame P.layout r (scale P k) Ω)
  (Y : R.Plans P) (Q : Strips.Decisions A Y)
  (j : Entries V κ n) (i : R.Groups j)

theorem fresh_integral (o : Ω) : A.integral (R.fresh P j) o ≤ A.integral (R.extra P) o := by
  rw [Frame.integral,Frame.integral,Fintype.sum_prod_type,Fintype.sum_option]
  have hz : A.width (R.fresh P j none) o = 0 := Lovasz.width_zero _ _
  rw [hz,zero_add]
  exact single_le_sum (f := fun x => ∑ y, A.width (R.extra P (x,y)) o)
    (fun _ _ => sum_nonneg fun _ _ => A.width_nn _ _) (mem_univ j.1)

variable (O : P.OnRows A)
  (hf : Embedding.factor P.Index (Coordinates V κ n d) (Distortion V d) ≤ s.p 1 / 32)
  (hm : ∀ o ∈ A.ν.support, A.B o = R.total P A Y Q o)
include O hf hm

theorem common_integral (o : Ω) (ho : o ∈ A.ν.support) :
    A.integral (R.both P) o ≤ 2 * (A.integral (R.base P) o + A.integral (R.extra P) o) := by
  let t := scale P k
  have hw : t.w = s.p (-31999680) := rfl
  have hg : t.g₀ = s.p (-32000704) := rfl
  have hκ : t.κ = s.p (-1025) := rfl
  let emb := R.embedding P hf
  let G := P.for_means hw hg hκ emb O.means
  obtain ⟨hmetric, _, hfields, _, _, _, _⟩ := P.for_means_fields hw hg hκ emb O.means
  have he : G.fields = Sum.elim (R.base P) (R.extra P) :=
    hfields.trans (R.coordinates P hf)
  have hη : s.p (-1) ≤ G.η := by
    rw [show G.η = _ from (Reset.geometry P emb t hw hg hκ O.means).2]
    linarith only [s.nn (-1)]
  have hx (a : Sparse.Slot (Fintype.card V)) (x y : P.Index) :
      |(R.aux a ∘ lift P) x - (R.aux a ∘ lift P) y| ≤ s.p (-13760000)*G.metric x y := by
    dsimp only [G]
    rw [hmetric]
    exact R.net.width_lip (install P) R.level (s.mono (by decide)) (mesh_bound R.tick) a x y
  let Z := R.profile P A Y Q hm
  have hh := Z.auxiliary he (fun a => R.aux a ∘ lift P) hη R.room.auxiliary hx o ho
  rw [Frame.Profile.energy_eq he] at hh
  rw [A.split_integral]
  exact hh

def rowBudget (w : Rows (n^2)) (o : Ω) :=
  budget (R.height j i) i.2 w P.layout.q (Sparse.oracle A o) (R.fresh P j) (R.both P)

theorem budget_bound (o : Ω) (ho : o ∈ A.ν.support) :
    (∑ w, R.rowBudget P A j i w o) ≤
      (3 * (4 + 2 * (Fintype.card (Entries V κ n) : ℝ))) * A.B o := by
  have h := total_budget (R.sparseBands P j i).positive i.2 (n^2)
    (Sparse.oracle_submodular A o) (by simp [Sparse.oracle,Competitor.table,(A.V o).normalized])
    P.layout.q (R.fresh P j) (R.both P)
  change _ ≤ A.integral (R.fresh P j) o + A.integral (R.both P) o at h
  refine h.trans ?_
  rw [mul_assoc 3]
  linarith only [R.fresh_integral P A j o,R.common_integral P A Y Q O hf hm o ho,
    A.integral_nn (R.base P) o,(R.profile P A Y Q hm).lower ho]

theorem budget_scale (he : Fintype.card (Entries V κ n) ≤ overhead n ^ 16)
    (o : Ω) (ho : o ∈ A.ν.support) :
    (∑ w, (12 * sparseRate n) * R.rowBudget P A j i w o) ≤ (overhead n:ℝ)^256 * A.B o := by
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (R.budget_bound P A Y Q j i O hf hm o ho)
    (mul_nonneg (by norm_num) (sparseRate_nn n))).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (sparse_budget_factor he) (A.nonneg o ho)

end
end SFM.LiveProgress.Reset.Design

