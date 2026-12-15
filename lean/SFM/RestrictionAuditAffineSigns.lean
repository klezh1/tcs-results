module

public import SFM.FiniteMenu

/-!
# Replacing every ratio check by ordinary paid affine signs

The enlarged list contains a numerator, a denominator, a difference
and one affine form per possible threshold. Unavailable ratios always
return the fixed default word, even if some of their cuts have smaller
support than the ratio itself.
-/

@[expose] public section
namespace SFM.ValueTree.Affine
open Finset Kernels FiniteMenu
open scoped Classical
noncomputable section

variable {Q I J : Type} [Fintype I] [Fintype J] (M : Menu Q I J) (N : ℕ)

abbrev Tests (I J : Type) (N : ℕ) := I ⊕ J ⊕ J ⊕ J ⊕ J × Fin N

def test : Tests I J N → Form Q
  | .inl i => M.form i
  | .inr (.inl j) => (M.ratio j).num
  | .inr (.inr (.inl j)) => (M.ratio j).den
  | .inr (.inr (.inr (.inl j))) => (M.ratio j).slack
  | .inr (.inr (.inr (.inr (j,u)))) => (M.ratio j).cut N u

def stock : Finset (Form Q) := listForms (test M N)

def index (a : Tests I J N) : ↥(stock M N) :=
  ⟨test M N a,mem_listForms _ _⟩

def decode (h : List Q) (z : Menu.Signs ↥(stock M N)) : Menu.Full I J N :=
  let b := fun a => z (index M N a)
  (fun i => b (.inl i),fun j =>
    if (M.ratio j).Supported h then
      ((b (.inr (.inl j))).1,!(b (.inr (.inr (.inl j)))).2,
        (b (.inr (.inr (.inr (.inl j))))).1,
        fun u => (b (.inr (.inr (.inr (.inr (j,u)))))).1)
    else (false,false,false,fun _ => false))

variable [Fintype Q]

theorem decode_observe (x : Q → ℝ) (h : List Q) :
    decode M N h (observe (stock M N) x h) = M.reply N x h := by
  apply Prod.ext
  · rfl
  · funext j
    simp only [decode,Menu.reply,Menu.restrictFull,Menu.full]
    by_cases hs : (M.ratio j).Supported h
    · obtain ⟨ha,hc⟩ := Ratio.extra_supported hs N
      have he (a : Tests I J N) (hp : (test M N a).Supported h) :
          observe (stock M N) x h (index M N a) =
            (decide (0 ≤ (test M N a).eval x),decide ((test M N a).eval x ≤ 0)) :=
        observe_form (index M N a).property hp x
      rw [ite_eq_left hs,ite_eq_left hs,he (.inr (.inl j)) hs.1,
        he (.inr (.inr (.inl j))) hs.2,he (.inr (.inr (.inr (.inl j)))) ha]
      simp only [fun u => he (.inr (.inr (.inr (.inr (j,u))))) (hc u),test,Ratio.checks]
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      change (!decide ((M.ratio j).den.eval x ≤ 0)) = decide (0 < (M.ratio j).den.eval x)
      rcases le_or_gt ((M.ratio j).den.eval x) 0 with h₀|h₀
      · rw [decide_eq_true h₀,decide_eq_false h₀.not_gt]; rfl
      · rw [decide_eq_false h₀.not_ge,decide_eq_true h₀]; rfl
    · rw [ite_eq_right hs,ite_eq_right hs]

end
end SFM.ValueTree.Affine
