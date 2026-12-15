module

public import SFM.BaseFieldProxy

/-!
# A sparse phase selected by an upper estimate

Any measured score between the actual fee and the calibrated
comparison bound leads to the same final funding guarantee.
-/

@[expose] public section
namespace SFM.Sparse.Parity.Plan
open Finset BaseField Board Widths SlabSlack Kernels FiniteMenu FiniteMenu.Trial
open scoped Classical
noncomputable section

variable {ι Y Z V : Type} [Fintype ι] [DecidableEq ι] [Fintype Y] [Fintype Z] [Nonempty Z]
  [DecidableEq V] {K M b : ℕ} {q : ι → ℝ} {R : ℕ → ℝ} {h : ℕ → ℕ}
  {U : Finset ι} {φ : ℕ → ι → ℝ} {ζ ε : ℝ}
  (P : Plan q φ K M h R ζ U ε b) (i : Families K) (w : Rows M)
  {s : Budget.Scale} {n m N : ℕ} {D : ι → ι → ℝ} {a δ u C : ℝ}
  {y : Y → ι → ℝ} {z : Z → ι → ℝ} {A : ι → Finset V} {L : List ι}
  (B : Prepared s n m N a δ u (R i.1) C D q y z)
  (H : Reference n A q L) (d : ℕ) (t : Instruction V ι → ℝ)
  {f : Finset V → ℝ}
  {Q : Type} [Fintype Q] {proj : Finset ι → Q}
  {G F : Finset (Form Q)} {Ξ : Finset ℚ} {l l' : List Q}
  {ν : Law (Fin m)} {x : Q → ℝ} {v r K' : ℕ}
  (S : Setup (joint (P.law i w) ν) (P.billForm i w proj)
    (fun a => P.twiceForm i w proj a.1) G F Ξ (cutoff (h i.1)) l)
  (out : PublicDraw (Fin r → P.Ticket i w × Fin m) K')
  (code : Fin K') (old : Fin v → Fin m) (p : Scores F Ξ (r*v))

theorem proxy_win (hf : IsSubmodular f)
    (hp : 0 < P.survey.bill (Competitor.table A f) i w)
    (off : ℝ) (he : Competitor.table A f = fun E => x (proj E)-off)
    (hl : l ⊆ l')
    {c : ℝ} (hc : 0 ≤ c)
    (rate : ∀ (b : P.Ticket i w × Fin m) k, 16 * Slots.mult (Fields ι Y Z) *
      Scene.factor (P.program i w B H b.1 b.2 k).W (SceneScale.depth n) ≤ c)
    (hit : Phase.Hit out (P.fresh i w ν (Competitor.table_submodular A hf H.disjoint) hp)
      (fun e => P.profileValue i w s y z N a δ u (Competitor.table A f)
        (greedyBase A (R i.1) i.2 w q L f) (old e))
      (6 * budget (R i.1) i.2 w q (Competitor.table A f) y z) (cutoff (h i.1)) code)
    (paid : ∀ (j : Fin r) (k : Fin v), let e := Phase.index j k
      let b := out.codes.decode code j
      let J := P.program i w B H b.1 b.2 (old k)
      let a := (p.M e).eval x + (p.L e).eval x / (p.a e : ℝ)
      (p.M e).Supported l' ∧ (p.L e).Supported l' ∧
      P.score i w B H d t f b (old k) ≤ a ∧
      a ≤ Scene.factor J.W (SceneScale.depth n) * J.amount f) :
    ∃ j k, S.pick (Phase.spread v (out.codes.decode code)) l' p (observe G x l') =
        some (Phase.index j k) ∧
      P.acceptable i w (Competitor.table A f) (out.codes.decode code j).1 ∧
      P.offer i w B H d t f (out.codes.decode code j) (old k) ≤
        (12*c) * budget (R i.1) i.2 w q (Competitor.table A f) y z := by
  have ht := Competitor.table_submodular A hf H.disjoint
  have rep := P.represents_translated i w (ν:=ν) ht hp off he
  let val (j : Fin r) (k : Fin v) :=
    let e := Phase.index j k
    (p.M e).eval x + (p.L e).eval x / (p.a e : ℝ)
  have upper (j : Fin r) (k : Fin v) :
      val j k ≤ c * P.profileValue i w s y z N a δ u (Competitor.table A f)
        (greedyBase A (R i.1) i.2 w q L f) (old k) (out.codes.decode code j) := by
    let b := out.codes.decode code j
    let J := P.program i w B H b.1 b.2 (old k)
    refine (paid j k).2.2.2.trans ?_
    refine (mul_le_mul_of_nonneg_left (P.amount_le i w B H (old k) b hf hp)
      (Scene.factor_nn J.W _)).trans ?_
    rw [← mul_assoc,mul_comm (Scene.factor _ _)]
    exact mul_le_mul_of_nonneg_right (rate b _) (P.profile_nn i w B H (old k) b hf)
  obtain ⟨j,k,hj,ha,hc'⟩ := Phase.choose_price S (P.deck.bands _ i.1.isLt).tick
    rep (P.fresh_covers i w ν ht hp) code hit hc hl p val
    (fun j _ k => ⟨(paid j k).1,(paid j k).2.1,rfl⟩) (fun j _ k => upper j k)
  refine ⟨j,k,hj,ha,?_⟩
  unfold offer
  exact (mul_le_mul_of_nonneg_left (paid j k).2.2.1
    (activation_range _ _ _).1.le).trans (hc'.trans_eq (by ring))

end
end SFM.Sparse.Parity.Plan
