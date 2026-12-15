module
public import SFM.SparseReply
public import SFM.FiniteMenuPrimaryQuality

/-!
# Public sparse lottery

A uniform point of a window induces the length-weighted strip law.
The extra phase has any finite public law. The lottery is read solely
from measured signs. One and the same coded draw works for every input
row with a positive charge. With zero charge the launch bit is false.
-/

@[expose] public section
namespace SFM.Sparse.Parity.Plan
open Finset Widths Folds Repair Kernels FiniteMenu SlabSlack BaseField
noncomputable section

variable {ι Q : Type} {Y : Type*}
  {q : ι → ℝ} {K m k : ℕ} {R : ℕ → ℝ} {h : ℕ → ℕ}
  {D : Finset ι} {φ : ℕ → ι → ℝ} {ζ δ : ℝ}
  (P : Plan q φ K m h R ζ D δ k) (i : Families K) (u : Rows m)
  (ν : SlabSlack.Law Y) {r L : ℕ}

theorem trial_count (r : ℕ) :
    (trials (joint (P.law i u) ν) r).support.card ≤
      (4 * h i.1 * ν.support.card)^r := by
  simp only [trials, Fintype.card_piFinset_const, joint, card_product,
    law, card_univ, Fintype.card_fin]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (P.mesh_count i u)) _

variable [Fintype ι] [DecidableEq ι] {f : Finset ι → ℝ}

def fresh (hf : IsSubmodular f) (hb : 0 < P.survey.bill f i u) :
    Profile (P.Ticket i u × Y) where
  μ := joint (P.law i u) ν
  h := R i.1
  pos := (P.deck.bands _ i.1.isLt).positive
  H x := P.mass i u f x.1
  nonneg x _ := P.mass_nn i u hf x.1
  b := P.survey.bill f i u
  integral := (joint_left _ _ (fun j => R i.1 * P.mass i u f j)).trans (P.average i u f)
  positive := hb

theorem fresh_covers (hf : IsSubmodular f) (hb : 0 < P.survey.bill f i u) :
    (P.fresh i u ν hf hb).Covers (cutoff (h i.1)) :=
  fun x _ => P.covers i u hf x.1

variable [Fintype Q] (proj : Finset ι → Q)
  {F G : Finset (Form Q)} {C : Finset ℚ} {l : List Q} {H B : ℕ}

theorem represents (w : Q → ℝ) (off : ℝ) (hf : IsSubmodular (fun A => w (proj A)-off))
    (hp : 0 < P.survey.bill (fun A => w (proj A)-off) i u) :
    Trial.Represents (joint (P.law i u) ν) (P.billForm i u proj)
      (fun x => P.twiceForm i u proj x.1) w
      (Trial.rescale (P.fresh i u ν hf hp) (P.deck.bands _ i.1.isLt).tick) := by
  refine ⟨rfl, P.billForm_eval i u proj w off, fun t _ => ?_⟩
  rw [Trial.rescale_twice]
  exact P.twiceForm_eval i u proj w off t.1

variable [DecidableEq Q]

theorem public_lottery (menus : Trial.menuForms F C (cutoff (h i.1)) ⊆ G)
    (stock : profileStock Q H B ⊆ F)
    (hh : 8 * h i.1 ≤ H) (hb : 4 * h i.1 ≤ B)
    (paid : P.addresses i u proj ⊆ l.toFinset)
    (hk : (4 * h i.1 * ν.support.card)^r ≤ L) :
    ∃ read : Menu.Signs ↥G → Bool × PublicDraw (Fin r → P.Ticket i u × Y) L,
      ∀ (w : Q → ℝ) (off : ℝ) (hf : IsSubmodular (fun A => w (proj A)-off)),
        let b := P.survey.bill (fun A => w (proj A)-off) i u
        let out := read (observe G w l)
        (out.1 = true ↔ 0 < b) ∧
        ∀ hp : 0 < b, out.2.abstractLaw =
          trials ((P.fresh i u ν hf hp).publicDraw (P.fresh_covers i u ν hf hp)) r := by
  let μ := joint (P.law i u) ν
  let Z := fun z : P.Ticket i u × Y => P.twiceForm i u proj z.1
  have bh := stock (P.billForm_mem i u proj hh hb)
  have bs := P.billForm_paid i u proj paid
  have zh (t) (_ : t ∈ μ.support) : Z t ∈ F := stock (P.twiceForm_mem i u proj hh hb t.1)
  have zs (t) (_ : t ∈ μ.support) : (Z t).Supported l := P.twiceForm_paid i u proj paid t.1
  obtain ⟨law,hlaw⟩ := Trial.read_public menus bh zh bs zs
  let fallback := trials μ r
  have hcard : fallback.support.card ≤ L := (P.trial_count i u ν r).trans hk
  have hmem : P.billForm i u proj ∈ G :=
    menus (subset_expand F (Trial.weights C (cutoff (h i.1))) 2 bh)
  let read := fun v : Menu.Signs ↥G =>
    (!(v ⟨_,hmem⟩).2, PublicDraw.cap fallback hcard (trials (law v) r))
  refine ⟨read, fun w off hf => ?_⟩
  have hζ := (P.deck.bands _ i.1.isLt).tick
  constructor
  · dsimp only [read]
    rw [observe_form hmem bs w, P.billForm_eval i u proj w off]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_le, div_pos_iff_of_pos_right hζ]
  · intro hp
    have cov := P.fresh_covers i u ν hf hp
    dsimp only [read]
    rw [hlaw w _ (P.represents i u ν proj w off hf hp) (Trial.rescale_covers _ hζ cov),
      Trial.rescale_draw _ hζ cov]
    exact PublicDraw.cap_eq fallback hcard hcard

end
end SFM.Sparse.Parity.Plan
