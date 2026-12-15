module
public import SFM.SparsePaid

/-!
# Agreement of the activation decisions on retained inputs

The transcript is a LiveProgress.Reply. Only the four-corner addresses
of occupied rows must have been visited. Every occurrence of a
translated input allows its own additive normalization. The total bill
and the twice-mass comparisons cancel it exactly.
-/

@[expose] public section
namespace SFM.Sparse.Parity.Plan
open Finset Widths Folds Repair Kernels FiniteMenu LiveProgress SlabSlack
noncomputable section

variable {ι Q : Type} [Fintype ι] [DecidableEq ι] [Fintype Q]
  {q : ι → ℝ} {K m k : ℕ} {R : ℕ → ℝ} {h : ℕ → ℕ}
  {D : Finset ι} {φ : ℕ → ι → ℝ} {ζ δ : ℝ}
  (P : Plan q φ K m h R ζ D δ k) (i : Families K) (u : Rows m)
  {Ω : Type*} {ν : Law Ω} {addr : Ω → Q → ℝ}
  {F G : Finset (Form Q)} {C : Finset ℚ} {l : List Q}
  {d H B : ℕ} {f : Ω → Finset ι → ℝ}

theorem reply_same (v : Reply ν addr G l)
    (menus : Trial.menuForms F C d ⊆ G) (hd : cutoff (h i.1) ≤ d)
    {j : P.Ticket i u}
    (pb : Reply.Paid (ν := ν) (f := addr) (l := l) F
      (fun o => P.survey.bill (f o) i u / ζ))
    (pz : Reply.Paid (ν := ν) (f := addr) (l := l) F
      (fun o => (2 * R i.1 * P.mass i u (f o) j) / ζ))
    {o o' : Ω} (ho : o ∈ ν.support) (ho' : o' ∈ ν.support) :
    P.Same i u (f o) (f o') j := by
  obtain ⟨b, hb, sb, eb⟩ := pb
  obtain ⟨z, hz, sz, ez⟩ := pz
  have he := (v.same o ho).symm.trans (v.same o' ho')
  have hζ := (P.deck.bands _ i.1.isLt).tick
  constructor
  · have hh := Trial.accept_congr menus hb hz sb sz he
    rw [eb o ho,ez o ho,eb o' ho',ez o' ho',div_le_div_iff_of_pos_right hζ,
      div_le_div_iff_of_pos_right hζ] at hh
    exact hh
  · intro a ha
    have hh := Trial.threshold_congr menus hb hz sb sz he a (ha.trans hd)
    rw [eb o ho,ez o ho,eb o' ho',ez o' ho',← mul_div_assoc,← mul_div_assoc,
      div_le_div_iff_of_pos_right hζ,div_le_div_iff_of_pos_right hζ] at hh
    exact hh

variable [DecidableEq Q] (proj : Finset ι → Q)

theorem payment (hstock : profileStock Q H B ⊆ F)
    (hh : 8 * h i.1 ≤ H) (hb : 4 * h i.1 ≤ B)
    (paid : P.addresses i u proj ⊆ l.toFinset)
    (translate : ∀ o ∈ ν.support, ∃ off, f o = fun U => addr o (proj U) - off) :
    Reply.Paid (ν := ν) (f := addr) (l := l) F
      (fun o => P.survey.bill (f o) i u / ζ) ∧
    ∀ j : P.Ticket i u, Reply.Paid (ν := ν) (f := addr) (l := l) F
      (fun o => (2 * R i.1 * P.mass i u (f o) j) / ζ) := by
  constructor
  · refine ⟨_,hstock (P.billForm_mem i u proj hh hb),P.billForm_paid i u proj paid,?_⟩
    intro o ho
    obtain ⟨off, h⟩ := translate o ho
    dsimp only
    rw [h]
    exact P.billForm_eval i u proj (addr o) off
  · intro j
    refine ⟨_,hstock (P.twiceForm_mem i u proj hh hb j),P.twiceForm_paid i u proj paid j,?_⟩
    intro o ho
    obtain ⟨off, h⟩ := translate o ho
    dsimp only
    rw [h]
    exact P.twiceForm_eval i u proj (addr o) off j

/-- One finite transcript provides common activations for every row.
No payment is required for an empty enlargement. -/
theorem decide_reply (v : Reply ν addr G l)
    (menus : Trial.menuForms F C d ⊆ G)
    (hstock : profileStock Q H B ⊆ F)
    (hh : ∀ i : Families K, 8 * h i.1 ≤ H)
    (hb : ∀ i : Families K, 4 * h i.1 ≤ B)
    (hd : ∀ i : Families K, cutoff (h i.1) ≤ d)
    (hf : ∀ o ∈ ν.support, IsSubmodular (f o))
    (translate : ∀ o ∈ ν.support, ∃ off, f o = fun U => addr o (proj U) - off)
    (paid : ∀ i, ∀ u ∈ occupied D q (R i.1) m i.2, P.addresses i u proj ⊆ l.toFinset) :
    Nonempty (P.Decision ν.support f) := by
  refine P.decide_all (nonempty_of_sum_ne_zero (ν.mass.trans_ne one_ne_zero)) hf ?_
  intro x hx y hy i u hu j
  obtain ⟨b,z⟩ := P.payment i u proj hstock (hh i) (hb i) (paid i u hu) translate
  exact P.reply_same i u v menus (hd i) b (z j) hx hy

omit [Fintype Q] in
theorem all_addresses_card (i : Families K) :
    ((occupied D q (R i.1) m i.2).biUnion (fun u => P.addresses i u proj)).card ≤
      16 * D.card * factor k (h i.1) := by
  refine card_biUnion_le.trans ((sum_le_sum fun j _ => P.addresses_card i j proj).trans ?_)
  rw [← mul_sum]
  exact (Nat.mul_le_mul_left _ (P.queries i)).trans_eq (by ring)

end
end SFM.Sparse.Parity.Plan
