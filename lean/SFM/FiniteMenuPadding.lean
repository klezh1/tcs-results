module

public import SFM.FiniteMenuPaddingScale
public import SFM.FiniteMenuProject
public import SFM.InternalPricePrograms
public import SFM.RestrictionAuditPadding

/-!
# Returning from a padded ground set

An embedding of the original elements realizes every original subset.
The additional elements have zero marginal cost on the padded oracle.
Queries and outputs are sent to their inverse images. Coin biases and
success probabilities agree exactly, before taking any prior average.
-/

@[expose] public section
namespace SFM.FiniteMenu.Padding
open Finset Kernels
open scoped Classical
noncomputable section

variable {α β I J : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Fintype I] [Fintype J] (e : α ↪ β) (M : Menu (Finset β) I J) {d H : ℕ}

omit [Fintype β] [DecidableEq α] [DecidableEq β] in
def address : Finset β → Finset α :=
  RestrictionAudit.expand (RestrictionAudit.pad e)

omit [Fintype β] [DecidableEq α] [DecidableEq β] in
theorem onto (S : Finset α) : address e (S.map e) = S :=
  RestrictionAudit.expand_pad e S

def input (x : {f : Finset α → ℝ // IsSubmodular f}) :
    {f : Finset β → ℝ // IsSubmodular f} :=
  ⟨x.val ∘ address e, RestrictionAudit.raw_submodular _ x.property⟩

def translated : Finset (Form (Finset α)) :=
  (forms M).image (project (address e) none)

omit [DecidableEq α] [DecidableEq β] in
theorem included : Projected M (address e) none (translated e M) where
  signs i := mem_image_of_mem _ (mem_union_left _
    (mem_union_left _ (mem_listForms M.form i)))
  num j := mem_image_of_mem _ (mem_union_left _
    (mem_union_right _ (mem_listForms (fun v => (M.ratio v).num) j)))
  den j := mem_image_of_mem _ (mem_union_right _
    (mem_listForms (fun v => (M.ratio v).den) j))

def policy (t : Policy (Finset β) (Menu.Signs I) (Finset β) M.Label [] d H) :
    Policy (Finset α) (Menu.Signs ↥(translated e M)) (Finset α)
      (menu (translated e M)).Label [] d H :=
  InternalPrice.report (address e) ((included e M).policy (by simp) offset_free t)

omit [Fintype β] [DecidableEq α] [DecidableEq β] in
theorem valid (x : Finset α → ℝ) (S : Finset β) :
    IsMinimizer x (address e S) ↔ IsMinimizer (x ∘ address e) S := by
  constructor
  · exact fun h T => h (address e T)
  · intro h T
    simpa only [Function.comp_apply, onto] using h (T.map e)

theorem reward_eq (x : Finset α → ℝ) :
    reward ((menu (translated e M)).exactProblem IsSubmodular) x ∘ address e =
      reward (M.exactProblem IsSubmodular) (x ∘ address e) := by
  funext S
  simp only [Function.comp_apply, reward]
  split <;> rename_i h <;> split <;> rename_i h' <;> try rfl
  · exact False.elim (h' ((valid e x S).mp h))
  · exact False.elim (h ((valid e x S).mpr h'))

theorem chance_eq (x : {f : Finset α → ℝ // IsSubmodular f})
    (t : Policy (Finset β) (Menu.Signs I) (Finset β) M.Label [] d H) :
    chance ((menu (translated e M)).exactProblem IsSubmodular)
      ((menu (translated e M)).exactProblem IsSubmodular).prob x (policy e M t) =
      chance (M.exactProblem IsSubmodular) (M.exactProblem IsSubmodular).prob (input e x) t := by
  rw [Simulation.chance_eq, Simulation.chance_eq, policy, InternalPrice.payoff_report,
    Projected.policy_payoff, local_none, reward_eq]
  rfl

/-- A common finite menu for all padded priors gives one for all original
priors. The sizes of the public lotteries may still depend on the prior. -/
theorem bayes (hb : Bayes (M.exactProblem IsSubmodular) d H) :
    Bayes ((menu (translated e M)).exactProblem IsSubmodular) d H := by
  intro ι _ π
  let ξ : Law {f : Finset β → ℝ // IsSubmodular f} ι :=
    ⟨input e ∘ π.sample, π.weight, π.nonneg, π.total⟩
  obtain ⟨a, μ, hs⟩ := hb ι ξ
  refine ⟨a, ⟨policy e M ∘ μ.sample, μ.weight, μ.nonneg, μ.total⟩, ?_⟩
  simp only [Law.mean, Function.comp_apply, chance_eq]
  exact hs

namespace Size
variable {n : ℕ} (D : Size n)

theorem bayes (M : Menu (Finset (Fin D.m)) I J)
    (hb : Bayes (M.exactProblem IsSubmodular) (cap n) H) :
    Bayes ((menu (translated (Fin.castLEEmb D.le) M)).exactProblem IsSubmodular) (cap n) H :=
  Padding.bayes _ _ hb

end Size
end
end SFM.FiniteMenu.Padding
