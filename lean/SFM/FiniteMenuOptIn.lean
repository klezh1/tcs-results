module

public import SFM.FiniteMenuGlobal

/-!
# Embedding branch-specific menus in the single machine menu

Branches may use a smaller alphabet internally. The simulation and
projection certificates below transport their policies without changing
the query or ratio budgets. Each constructor has all table-independent
parameters before any of the real table, likelihood or input arguments.
-/

@[expose] public section
namespace SFM.FiniteMenu.Global

open Finset Kernels Catalogue
open scoped Classical
noncomputable section

variable {n : ℕ} (P : Global n) {I J : Type} [Fintype I] [Fintype J]

/-- The stock for all named fixed-size constructions, without extensions. -/
def standard (n ceiling : ℕ) : Global n := {limit := ceiling}

def includeMenu {n : ℕ} (P : Global n) (M : Menu (Addr n) I J) : Global n :=
  { P with extra := P.extra ∪ forms M }

def extra_sim (M : Menu (Addr n) I J) (h : forms M ⊆ P.extra) :
    Simulation M P.observation :=
  cover M (h.trans (P.extra_in.trans P.measured_in))

def included (M : Menu (Addr n) I J) : Simulation M (P.includeMenu M).observation :=
  (P.includeMenu M).extra_sim M subset_union_right

def measured_sim {F : Forms n} (h : F ⊆ P.measured) :
    Simulation (menu F) P.observation := inclusion (h.trans P.measured_in)

def aggregate_sim {F : Forms n} (h : F ⊆ P.aggregate) :
    Simulation (menu F) P.observation := inclusion (h.trans P.aggregate_in)

/-- Use one containing menu after listing finite families of branch-specific
menus and finite families on every canonical minor. Index and label types
can change even within one dimension. -/
def fromMenus {n : ℕ} (ceiling : ℕ) (C : Finset ℚ)
    {A : Type*} [Fintype A] {I J : A → Type} [∀ t, Fintype (I t)] [∀ t, Fintype (J t)]
    (M : ∀ t, Menu (Addr n) (I t) (J t))
    {B : Fin (n+1) → Type*} [∀ k, Fintype (B k)]
    {I' J' : (k : Fin (n+1)) → B k → Type}
    [∀ k t, Fintype (I' k t)] [∀ k t, Fintype (J' k t)]
    (L : ∀ k t, Menu (Addr k.val) (I' k t) (J' k t)) : Global n :=
  ⟨ceiling, C, collect M, collectLocal L⟩

def branch {A : Type*} [Fintype A] {I J : A → Type} [∀ t, Fintype (I t)]
    [∀ t, Fintype (J t)] (M : ∀ t, Menu (Addr n) (I t) (J t))
    (h : collect M ⊆ P.extra) (t : A) : Simulation (M t) P.observation :=
  P.extra_sim (M t) ((collect_subset M t).trans h)

theorem minor_branch {B : Fin (n+1) → Type*} [∀ k, Fintype (B k)]
    {I' J' : (k : Fin (n+1)) → B k → Type}
    [∀ k t, Fintype (I' k t)] [∀ k t, Fintype (J' k t)]
    (L : ∀ k t, Menu (Addr k.val) (I' k t) (J' k t))
    (h : ∀ k, collectLocal L k ⊆ P.minors k) (k : Fin (n+1)) (t : B k)
    (φ : Addr k.val → Addr n) (o : Option (Addr n)) :
    Projected (L k t) φ o P.target := by
  apply Projected.of_subset
  exact (projections_mono ((collect_subset (L k) t).trans (h k))).trans
    ((gather_subset P.minors k).trans (P.minors_in.trans P.measured_in))

theorem arbitrary_minor {β : Type} [Fintype β] (hn : Fintype.card β ≤ n)
    (M : Menu (Finset β) I J)
    (he : transport (canonical β) (forms M) ⊆ P.minors (sizeIndex hn))
    (φ : Finset β → Addr n) (o : Option (Addr n)) :
    Projected M φ o P.target :=
  Catalogue.arbitrary P.minors hn M he (P.minors_in.trans P.measured_in) φ o

theorem fixed_project {m : ℕ} (hm : m ≤ n) {F : Forms m}
    (hf : F ⊆ P.fixed m) (φ : Addr m → Addr n) (o : Option (Addr n)) :
    Projected (menu F) φ o P.target :=
  projected_of_forms ((projections_mono hf).trans
    ((P.fixed_minor ⟨m,Nat.lt_succ_of_le hm⟩).trans P.measured_in)) φ o

theorem sign_project {β : Type} [Fintype β] [DecidableEq β] (hn : Fintype.card β ≤ n)
    (φ : Finset β → Addr n) (o : Option (Addr n)) :
    Projected (SignMenu.menu β) φ o P.target :=
  Local.projected ((P.family hn).trans P.measured_in) φ o

theorem rectangle_project {m : ℕ} (hm : m ≤ n) (φ : Addr m → Addr n) (o : Option (Addr n)) :
    Projected (menu (MeasuredSample.rectForms (Fin m))) φ o P.target :=
  P.fixed_project hm (fun _ ha => mem_union_left _ (mem_union_left _ ha)) φ o

variable {L R k j : ℕ}

theorem pilot {m : ℕ} (hl : L ≤ P.bound) (hr : R ≤ P.bound)
    (hk : k ≤ P.bound) (hj : j ≤ P.bound) :
    MeasuredSample.Pilot.stock (Fin m) L R k j ⊆ P.fixed m :=
  (MeasuredSample.Pilot.stock_le_pool hl hr hk hj).trans
    (fun _ ha => mem_union_left _ (mem_union_right _ ha))

theorem pilot_in (hl : L ≤ P.bound) (hr : R ≤ P.bound)
    (hk : k ≤ P.bound) (hj : j ≤ P.bound) :
    MeasuredSample.Pilot.stock (Fin n) L R k j ⊆ P.target :=
  (P.pilot hl hr hk hj).trans (P.fixed_in.trans P.measured_in)

theorem pilot_project {m : ℕ} (hm : m ≤ n) (hl : L ≤ P.bound) (hr : R ≤ P.bound)
    (hk : k ≤ P.bound) (hj : j ≤ P.bound) (φ : Addr m → Addr n) (o : Option (Addr n)) :
    Projected (menu (MeasuredSample.Pilot.stock (Fin m) L R k j)) φ o P.target :=
  P.fixed_project hm (P.pilot hl hr hk hj) φ o

/-- A single budget for pilot ratio coins across all canonical minor sizes.
It bounds one launch, not the number of launches in an adaptive run. -/
def pilotSignals : ℕ := univ.sup fun m : Fin (n+1) =>
  MeasuredSample.Pilot.signalCap (Fin m.val) P.bound P.bound P.bound P.bound

theorem pilot_signals {m : ℕ} (hm : m ≤ n) (hl : L ≤ P.bound) (hr : R ≤ P.bound)
    (hk : k ≤ P.bound) (hj : j ≤ P.bound) :
    MeasuredSample.Pilot.signals (Fin m) L R k j ≤ P.pilotSignals :=
  (MeasuredSample.Pilot.signals_le_cap hl hr hk hj).trans
    (le_sup (f := fun i : Fin (n+1) =>
      MeasuredSample.Pilot.signalCap (Fin i.val) P.bound P.bound P.bound P.bound)
      (mem_univ ⟨m,Nat.lt_succ_of_le hm⟩))

end
end SFM.FiniteMenu.Global
