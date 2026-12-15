module

public import SFM.CenterUpdateTilt
public import SFM.PressureAssembly

/-!
# The actual tree bounds and within-slab tests

The same connected components serve the two pressure arguments and
the slab observation experiment. Within one component we sum edge
disagreement. Distinct components instead supply a lower bound on
both orientations of disagreement.
-/

@[expose] public section
namespace SFM.CenterUpdate.Current.Active
open Finset Budget SlabSlack Pressure
open scoped Classical
noncomputable section

variable {V Ω σ κ α β O J : Type*} [Fintype V] [Fintype Ω] [Fintype κ] {s : Scale}
    {H : Current s V Ω σ κ} [Fintype α] [DecidableEq α] (P : H.Active α)

def atomTree (i : P.Index) : Tree P.distance (s.p (-31680000)) (P.members i) := by
  cases ht : H.tag (P.mark i) with
  | none =>
    rw [P.marked_none ht]
    exact Tree.single P.pseudo _ _
  | some z => exact Classical.choice (P.tree ht)

def edges (i : P.Index) := (P.atomTree i).E

theorem member_count (i : P.Index) : ((P.members i).card : ℝ) ≤ s.p 32000 := by
  cases ht : H.tag (P.mark i) with
  | none =>
    rw [P.marked_none ht,card_singleton,Nat.cast_one]
    exact s.pzero ▸ s.mono (show (0:ℤ) ≤ 32000 by decide)
  | some z =>
    exact (Nat.cast_le.mpr (card_le_card ((P.forest z).sub _ (P.marked_some ht)))).trans
      (P.region_bound z)

theorem edge_count (i : P.Index) : ((P.edges i).card : ℝ) ≤ s.p 32000 :=
  (Nat.cast_le.mpr (Nat.le_of_succ_le (P.atomTree i).count)).trans (P.member_count i)

theorem edge_present {i : P.Index} {e : α × α} (he : e ∈ P.edges i) : H.treated (P.mark i) := by
  intro hn
  have hh := (P.atomTree i).count
  have hm : (P.members i).card = 1 := by rw [P.marked_none hn,card_singleton]
  have hc : 0 < (P.atomTree i).E.card := card_pos.mpr ⟨_,he⟩
  omega

theorem edge_birth (i : P.Index) (e : α × α) (he : e ∈ P.edges i) :
    P.vertex e.1 ∉ H.marks ∧ P.vertex e.2 ∉ H.marks ∧
    H.birth.d (P.vertex e.1) (P.vertex e.2) ≤ s.p (-31680000) := by
  have ht := P.edge_present he
  obtain ⟨ha,hb,hc⟩ := (P.atomTree i).edges _ he
  exact ⟨H.tag_free (fun h => ht ((P.member_tag ha).symm.trans h)),
    H.tag_free (fun h => ht ((P.member_tag hb).symm.trans h)),hc⟩

theorem edge_now (i : P.Index) (e : α × α) (he : e ∈ P.edges i) :
    H.now.raw (P.vertex e.1) (P.vertex e.2) ≤ 2 * s.p (-31680000) := by
  obtain ⟨hi,hj,hd⟩ := P.edge_birth i e he
  exact H.birth.treated_edge H.now H.marks H.fresh (xi_small s)
    (H.mass.trans (reject_small s)) (b_small s) H.off hi hj hd

theorem tree_bound (i : P.Index) :
    PressureAssembly.Probe.TreeBound (P.members i) (P.leader i)
      (fun x y => H.now.raw (P.vertex x) (P.vertex y)) (2*s.p (-31648000)) := by
  refine ⟨P.inside _,P.edges _,(P.atomTree i).spans,(sum_le_sum (P.edge_now i)).trans ?_⟩
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (P.edge_count i)
    (mul_nonneg (by norm_num) (s.nn _))).trans_eq ?_
  rw [mul_left_comm,s.mul]
  rfl

theorem slab_signal {z : H.Survivor} {i j : P.Index} (hi : i ∈ P.layout.atoms z)
    (hj : j ∈ P.layout.atoms z) (hne : i ≠ j)
    {x y : α} (hx : x ∈ P.layout.A i) (hy : y ∈ P.layout.A j) :
    s.p (-31680000) / 2 * H.now.z ≤ H.now.g (P.vertex x) (P.vertex y) ∧
    ∀ o, H.now.g (P.vertex x) (P.vertex y) / 4 ≤ H.now.joint (P.vertex x) (P.vertex y) o := by
  have ha := P.in_list.mp hi
  have hb := P.in_list.mp hj
  have hx' := (P.member_tag hx).trans ha
  have hy' := (P.member_tag hy).trans hb
  have hx₀ := (H.tag_eq.mp hx').1
  have hy₀ := (H.tag_eq.mp hy').1
  refine H.birth.slab_pair H.now H.marks H.fresh (xi_small s) (H.mass.trans (reject_small s))
    (b_small s) H.off (H.tag_free (Option.ne_none_iff_exists'.mpr ⟨_,hx'⟩))
    (H.tag_free (Option.ne_none_iff_exists'.mpr ⟨_,hy'⟩))
    (H.interior (P.live x)).1 (H.interior (P.live x)).2
    (H.interior (P.live y)).1 (H.interior (P.live y)).2
    (P.cross ha hb hne hx hy).le ?_
  apply abs_le.mpr
  constructor <;> linarith only [hx₀.1,hx₀.2,hy₀.1,hy₀.2,H.intervals.narrow z,
    s.nn (-31999680),s.step_le (show (-31999680 : ℤ) < -31680000 by decide)]

variable [Fintype σ] [LinearOrder β]

theorem edge_control {r : α ↪ β} {t : Slab.Scale P.Index} (L : Family P.layout r t O J)
    (he : ∀ x y, L.ν.mean (fun o => disagreement (L.V o).X x y) =
      H.now.raw (P.vertex x) (P.vertex y)) : L.EdgeControl (s.p 32000) (s.p (-31680000)) := by
  refine ⟨P.edges,fun i _ => ⟨(P.atomTree i).spans,P.edge_count i,fun e h => ?_⟩⟩
  rw [he]
  exact P.edge_now i e h

end
end SFM.CenterUpdate.Current.Active
