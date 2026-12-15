module

public import SFM.PriorOracleBound
public import SFM.PriorStationRoutes
public import SFM.EpochCountsResetCost

/-!
# From prior controllers to the value-query theorem

The public alphabet may depend on the finite prior. The finite menu
of value comparisons must be fixed before that prior is supplied.
The grid, the padded size and the worst-case number of calls are
fixed at the same earlier point.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset RestrictionAudit InformationCost Budget Kernels
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n : ℕ} {s : Scale} {G : Grid s n} {M : FiniteMenu.Global n}

/-- Only this interface is parameterized by the physical measurements. -/
def Implements (G : Grid s n) (M : FiniteMenu.Global n) (hn : 2 ≤ n) :=
  ∀ (ι : Type) [Fintype ι] (π : Input n ι),
    ∃ (k : ℕ) (C : Ground n → Type) (L : Inventory (duration n) G ι C),
      L.Physical M (Fin k) π hn

def Sufficient (D : FiniteMenu.Padding.Size n) :=
  ∃ (G : Grid D.scale D.m) (M : FiniteMenu.Global D.m) (h : D.Large), Implements G M h.two

theorem prior_bound {d : ℕ} (h : Large s n) (hd : s.p 63999967 ≤ d)
    (a : Implements G M h.two) :
    Bayes (M.observation.exactProblem IsSubmodular) d (duration n) := by
  intro ι _ π
  obtain ⟨k,C,L,p⟩ := a ι π
  obtain ⟨V,c,r,ha,hb,hq⟩ := (p.routes h).install h.actual rfl
  have hs := V.start_cost c r h.bounds h.poly
  have hf := V.feedback h.bounds (Program.family M h.actual) ha hb hq hs
  have hi := V.installed_cost c h.two h.actual h.poly
  exact V.policy h.bounds rfl hd hf hi (V.reset_cost c h.bounds h.poly hf)

theorem oracle_bound {α : Type} [Fintype α] [DecidableEq α]
    (D : FiniteMenu.Padding.Size (Fintype.card α)) (M : FiniteMenu.Global D.m)
    (hb : Bayes (M.observation.exactProblem IsSubmodular)
      (FiniteMenu.Padding.cap (Fintype.card α)) (duration D.m)) :
    ValueTree.Solves α ⌈(Fintype.card α : ℝ)^((2 : ℝ) - 1 / 1000000)⌉₊ := by
  let e := (Fintype.equivFin α).toEmbedding.trans (Fin.castLEEmb D.le)
  exact ValueTree.of_bayes _ (FiniteMenu.Padding.bayes e M.observation hb)

theorem Sufficient.solves {α : Type} [Fintype α] [DecidableEq α]
    {D : FiniteMenu.Padding.Size (Fintype.card α)} (h : Sufficient D) :
    ValueTree.Solves α ⌈(Fintype.card α : ℝ)^((2 : ℝ) - 1 / 1000000)⌉₊ := by
  obtain ⟨G,M,hs,hp⟩ := h
  exact oracle_bound D M (prior_bound hs D.depth hp)

theorem eventually_solves
    (h : ∀ {n : ℕ} (D : FiniteMenu.Padding.Size n), D.Large → Sufficient D) :
    ∃ N, ∀ (α : Type) [Fintype α] [DecidableEq α], N ≤ Fintype.card α →
      ValueTree.Solves α ⌈(Fintype.card α : ℝ)^((2 : ℝ) - 1 / 1000000)⌉₊ := by
  obtain ⟨N,hN⟩ := FiniteMenu.Padding.exists_large
  refine ⟨N,?_⟩
  intro α _ _ hn
  obtain ⟨D,hD⟩ := hN _ hn
  exact (h D hD).solves

end
end SFM.Prior.Control
