module

public import SFM.LiveProgressChange

/-!
# Preparing the sparse fields on an actual center

The basis for each low support uses the ordinary birth metric and
the original angles. It is chosen before any perturbation. The
clipped fields stay fixed outside the exposed set. On high supports
there are no nonzero fields outside that set, so direct construction
at the current geometry suffices.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset
open Finset Sparse CenterUpdate
open scoped Classical
noncomputable section

variable {V Ω σ κ : Type*} [Fintype V] [Fintype Ω] [Fintype κ] [DecidableEq V]
  {s : Budget.Scale} (H : CenterUpdate.Current s V Ω σ κ)
  {n d : ℕ} {a ε ζ : ℝ} (k : κ)

def perturb := if H.G.factor k ≤ s.p (-960000) then allowance s else 0

def initial (g : Grid s n (Fintype.card V) (H.G.factor k) a ε ζ d) :=
  (Series.prepare (H.G.available k) g
    (edge_pseudo (old_pseudo H (H.G.factor_nonneg k)) (original H))).choose

def saved (g : Grid s n (Fintype.card V) (H.G.factor k) a ε ζ d)
    (t : FieldIndex n (Fintype.card V)) (i : V) :=
  if H.G.factor k ≤ s.p (-960000) then
    entry (H.G.factor k) a ε ζ d
      (fun j y z => max 0 (initial H k g j y z - allowance s)) t i
  else 0

variable [Fintype σ]

theorem prepare (g : Grid s n (Fintype.card V) (H.G.factor k) a ε ζ d) :
    ∃ v : Sparse.Data V n, Series s (H.G.outside k) (H.G.available k)
        (edge (H.G.scaled k) H.q) (H.G.factor k) a ε ζ (perturb H k) d v ∧
      ∀ t i, i ∉ exposed H → entry (H.G.factor k) a ε ζ d v t i = saved H k g t i := by
  by_cases hr : H.G.factor k ≤ s.p (-960000)
  · obtain ⟨v, hv, he⟩ := (Series.prepare (H.G.available k) g
      (edge_pseudo (old_pseudo H (H.G.factor_nonneg k)) (original H))).choose_spec
      _ _ _ (change H hr) (.inr ⟨hr,allowance_le s⟩)
    rw [perturb, ite_eq_left hr]
    refine ⟨v,hv,fun t i hi => ?_⟩
    rw [saved, ite_eq_left hr]
    exact he t i (show shift H i = 0 from ite_eq_right hi)
  · obtain ⟨v,hv⟩ := Series.direct (H.G.available k) g (edge_pseudo (H.G.scaled_pseudo k) H.q)
    rw [perturb, ite_eq_right hr]
    refine ⟨v,hv,fun t i hi => ?_⟩
    rw [saved, ite_eq_right hr]
    exact hv.exterior t (by_contra fun hx => hi (marked H (H.high k (lt_of_not_ge hr) i hx)))

def fraction (V : Type*) [Fintype V] (n : ℕ) := Grid.fraction n (Fintype.card V)

structure Sheets (n : ℕ) (a ζ : ℝ) where
  depth : κ → ℕ
  limit : ∀ k, depth k ≤ Nat.clog 2 (n^2)
  grid : ∀ k, Grid s n (Fintype.card V) (H.G.factor k) a (fraction V n) ζ (depth k)
  data : κ → Sparse.Data V n
  valid : ∀ k, Series s (H.G.outside k) (H.G.available k)
    (edge (H.G.scaled k) H.q) (H.G.factor k) a (fraction V n) ζ (perturb H k)
      (depth k) (data k)
  unchanged : ∀ k t i, i ∉ exposed H →
    entry (H.G.factor k) a (fraction V n) ζ (depth k) (data k) t i = saved H k (grid k) t i

theorem sheets (hz : Tick s ζ) (hn : s.n = n)
    (ha : s.p (-2) ≤ a) (ha' : a ≤ 1)
    (hpoly : 1024 * (levels (Fintype.card V) : ℝ) ≤ s.p 1) :
    Nonempty (Sheets H n a ζ) := by
  choose d hd hg using fun u => Grid.choose hz (H.G.factor u) hn (H.supports.hi u) ha ha' hpoly
  choose v hv he using fun u => prepare H u (hg u)
  exact ⟨⟨d,hd,hg,v,hv,he⟩⟩

end
end SFM.LiveProgress.Reset
