module

public import SFM.RestrictionAuditSearchSystem

/-!
# Rational descriptions of complete signatures

The two signs of a form distinguish an exact zero from either strict sign.
Pairwise order supplies the test for a correct answer. The final family
of constraints enforces submodularity on the entire table.
-/

@[expose] public section
namespace SFM.ValueTree.Affine.Search
open Finset Kernels

variable {Q : Type}

def neg (a : Form Q) : Form Q := a.combine a (-1) 0

def signed (a : Form Q) (v : Bool) : Clause Q :=
  if v then (a,false) else (neg a,true)

theorem eval_neg [Fintype Q] (a : Form Q) (x : Q → ℝ) : (neg a).eval x = -a.eval x := by
  simp [neg,Form.eval_combine]

theorem signed_iff [Fintype Q] (a : Form Q) (v : Bool) (x : Q → ℝ) :
    holds (signed a v) x ↔ decide (0 ≤ a.eval x) = v := by
  cases v <;> simp [holds,signed,bound,eval_neg]

def term [DecidableEq Q] (q : Q) : Form Q :=
  ⟨0,fun r => if r = q then 1 else 0⟩

theorem eval_term [Fintype Q] [DecidableEq Q] (q : Q) (x : Q → ℝ) :
    (term q).eval x = x q := by
  simp [term,Form.eval,apply_ite Rat.cast,ite_mul]

abbrev Tag (F : Finset (Form Q)) := Menu.Signs ↥F × (Q × Q → Bool)
abbrev Index (F : Finset (Form Q)) := ↥F ⊕ ↥F ⊕ (Q × Q) ⊕ (Q × Q)

variable {α : Type} [DecidableEq α] (F : Finset (Form (Finset α)))

def constraint (u : Tag F) : Index F → Clause (Finset α)
  | .inl i => signed i.val (u.1 i).1
  | .inr (.inl i) => signed (neg i.val) (u.1 i).2
  | .inr (.inr (.inl (A,B))) => signed ((term B).combine (term A) 1 (-1)) (u.2 (A,B))
  | .inr (.inr (.inr (A,B))) =>
    (((term A).combine (term B) 1 1).combine
       ((term (A ∪ B)).combine (term (A ∩ B)) 1 1) 1 (-1),false)

variable [Fintype α]

noncomputable def tag (x : Finset α → ℝ) : Tag F :=
  (fun i => (decide (0 ≤ i.val.eval x),decide (i.val.eval x ≤ 0)),
    fun p => decide (x p.1 ≤ x p.2))

theorem ordered (A B : Finset α) (x : Finset α → ℝ) :
    decide (0 ≤ ((term B).combine (term A) 1 (-1)).eval x) = decide (x A ≤ x B) := by
  apply decide_eq_decide.mpr
  simp only [Form.eval_combine,eval_term,Rat.cast_neg,Rat.cast_one]
  constructor <;> intro h <;> linarith only [h]

theorem submodular (A B : Finset α) (x : Finset α → ℝ) :
    holds (((term A).combine (term B) 1 1).combine
       ((term (A ∪ B)).combine (term (A ∩ B)) 1 1) 1 (-1),false) x ↔
       x (A ∪ B) + x (A ∩ B) ≤ x A + x B := by
  simp only [holds,bound,Form.eval_combine,eval_term,Rat.cast_neg,Rat.cast_one,
    Bool.false_eq_true,ite_false]
  constructor <;> intro h <;> linarith only [h]

variable [Encodable α]

def clauses (u : Tag F) : Finset (Clause (Finset α)) :=
  univ.image (constraint F u)

theorem clauses_iff (u : Tag F) (x : Finset α → ℝ) :
    accepts (clauses F u) x ↔ IsSubmodular x ∧ tag F x = u := by
  have mem (i : Index F) : constraint F u i ∈ clauses F u :=
    mem_image_of_mem _ (mem_univ _)
  constructor
  · intro h
    refine ⟨fun A B => (submodular A B x).mp (h _ (mem (.inr (.inr (.inr (A,B)))))),
      Prod.ext (funext fun i => Prod.ext ?_ ?_) (funext ?_)⟩
    · exact (signed_iff i.val _ x).mp (h _ (mem (.inl i)))
    · have he := (signed_iff (neg i.val) (u.1 i).2 x).mp (h _ (mem (.inr (.inl i))))
      simpa [tag,eval_neg] using he
    · rintro ⟨A,B⟩
      exact (ordered A B x).symm.trans ((signed_iff _ _ x).mp
        (h _ (mem (.inr (.inr (.inl (A,B)))))))
  · rintro ⟨hx,rfl⟩ a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    rcases i with i|i|⟨A,B⟩|⟨A,B⟩
    · exact (signed_iff _ _ x).mpr rfl
    · simp [constraint,signed_iff,tag,eval_neg]
    · exact (signed_iff _ _ x).mpr (ordered A B x)
    · exact (submodular A B x).mpr (hx A B)

end SFM.ValueTree.Affine.Search
