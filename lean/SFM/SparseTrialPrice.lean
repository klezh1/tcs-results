module
public import SFM.SparseCalibration
public import SFM.SparsePhasePrice
public import SFM.SparsePublic

/-!
# From observations to a funded row

The joint signal comprises the strip and its fresh shift. The public
minimum pairs this signal with a stored phase. The old phase witnessing
the tail bound need not be used by the algorithm.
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

omit [Nonempty Z] in
theorem represents_translated {g : Finset ι → ℝ} (hg : IsSubmodular g)
    (hp : 0 < P.survey.bill g i w) (off : ℝ) (he : g = fun E => x (proj E)-off) :
    Represents (joint (P.law i w) ν) (P.billForm i w proj)
      (fun b => P.twiceForm i w proj b.1) x
      (rescale (P.fresh i w ν hg hp) (P.deck.bands _ i.1.isLt).tick) := by
  subst g
  exact P.represents i w ν proj x off hg hp

theorem win (hf : IsSubmodular f)
    (hp : 0 < P.survey.bill (Competitor.table A f) i w)
    (off : ℝ) (he : Competitor.table A f = fun E => x (proj E)-off)
    (hl : l ⊆ l') (hd : 0 < d) (hu : u = R i.1 / d)
    {c : ℝ} (hc : 0 ≤ c)
    (rate : ∀ (b : P.Ticket i w × Fin m) k, 16 * Slots.mult (Fields ι Y Z) *
      Scene.factor (P.program i w B H b.1 b.2 k).W (SceneScale.depth n) ≤ c)
    (hit : Phase.Hit out (P.fresh i w ν (Competitor.table_submodular A hf H.disjoint) hp)
      (fun e => P.profileValue i w s y z N a δ u (Competitor.table A f)
        (greedyBase A (R i.1) i.2 w q L f) (old e))
      (6 * budget (R i.1) i.2 w q (Competitor.table A f) y z) (cutoff (h i.1)) code)
    (paid : ∀ j, (S.inspect (out.codes.decode code j) (observe G x l)).1 = true →
      ∀ k : Fin v, let e := Phase.index j k
      (p.M e).Supported l' ∧ (p.L e).Supported l' ∧
      (p.M e).eval x + (p.L e).eval x / (p.a e : ℝ) =
        P.score i w B H d t f (out.codes.decode code j) (old k))
    (good : ∀ j, (S.inspect (out.codes.decode code j) (observe G x l)).1 = true →
      ∀ k : Fin v, let b := out.codes.decode code j
      (P.program i w B H b.1 b.2 (old k)).T.good f t) :
    ∃ j k, S.pick (Phase.spread v (out.codes.decode code)) l' p (observe G x l') =
        some (Phase.index j k) ∧
      P.acceptable i w (Competitor.table A f) (out.codes.decode code j).1 ∧
      P.offer i w B H d t f (out.codes.decode code j) (old k) ≤
        (12*c) * budget (R i.1) i.2 w q (Competitor.table A f) y z := by
  have ht := Competitor.table_submodular A hf H.disjoint
  have rep := P.represents_translated i w (ν:=ν) ht hp off he
  obtain ⟨j,k,hj,ha,hc'⟩ := Phase.choose_price S (P.deck.bands _ i.1.isLt).tick
    rep (P.fresh_covers i w ν ht hp) code hit hc hl p
    (fun j k => P.score i w B H d t f (out.codes.decode code j) (old k))
    paid (fun j hj k => P.compare i w B H d t (old k) (out.codes.decode code j)
      hf hp hd hu (good j hj k) (rate _ _))
  exact ⟨j,k,hj,ha,hc'.trans_eq (by ring)⟩

end
end SFM.Sparse.Parity.Plan

