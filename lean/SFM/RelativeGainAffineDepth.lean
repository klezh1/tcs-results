module

public import SFM.RestrictionAuditAffine
public import SFM.FiniteMenuOffsets

/-!
# Finite affine solvers at arbitrary depth

Increasing the depth bound requires no additional queries. At small
sizes a deterministic cubic comparison plan belongs to the same model.
When the ground is empty there is no need to query it.
-/

@[expose] public section
namespace SFM.ValueTree.Affine
open Finset Kernels FiniteMenu
open scoped Classical
noncomputable section

variable {α Q Y : Type} [Fintype α] [DecidableEq α] [Fintype Q] [DecidableEq Q]
    {d e : ℕ}

private theorem widen (F : Finset (Form Q)) (p : Plan F Y d) (h : d ≤ e) :
    ∃ r : Plan F Y e, ∀ (l : List Q) (x z : Q → ℝ),
      run x (read F l z r) = run x (read F l z p) := by
  induction p generalizing e with
  | output y => exact ⟨.output y,fun _ _ _ => rfl⟩
  | query q _ ih =>
    cases e with
    | zero => omega
    | succ e =>
      choose r hr using fun a => ih a (Nat.le_of_succ_le_succ h)
      refine ⟨.query q r,fun l x z => ?_⟩
      simp only [read,run,hr]

theorem Solves.mono (hs : Solves α d) (h : d ≤ e) : Solves α e := by
  obtain ⟨F,b,L,hl,_,hx⟩ := hs
  choose r hr using fun p : Plan F (Finset α) d => widen F p h
  refine ⟨F,b,L.map r,(List.length_map _).trans hl,fun _ _ x => depth x _,?_⟩
  intro x ht
  have hhit : hits ((L.map r).map (tree F)) x = hits (L.map (tree F)) x := by
    simp only [hits,List.map_map,Function.comp_def,tree,hr]
    rfl
  simpa only [success,hhit,List.length_map] using hx x ht

private theorem replay_signs (F : Finset (Form Q)) (p : Plan F Y d)
    (x : Q → ℝ) (l : List Q) (z : Q → ℝ) (hz : ∀ q ∈ l, z q = x q) :
    (run x (read F l z p)).2 = (SignOracle.finish (observe F) x l p).2 := by
  induction p generalizing l z with
  | output => rfl
  | query q k ih =>
    let y := Function.update z q (x q)
    have hy : ∀ a ∈ q :: l, y a = x a := by
      intro a ha
      by_cases e : a = q
      · simp [y,e]
      · exact (Function.update_of_ne e _ _).trans (hz a ((List.mem_cons.mp ha).resolve_left e))
    rw [read,run,SignOracle.finish]
    change (run x (read F (q :: l) y (k (observe F y (q :: l))))).2 = _
    rw [observe_congr hy]
    exact ih _ _ _ hy

theorem deterministic {F : Finset (Form (Finset α))} (p : Plan F (Finset α) d)
    (h : ∀ x, IsSubmodular x → IsMinimizer x (SignOracle.finish (observe F) x [] p).2) :
    Solves α d := by
  refine ⟨F,0,[p],rfl,fun _ _ x => depth x _,?_⟩
  intro x hx
  have hp : IsMinimizer x (run x (tree F p)).2 := by
    rw [tree,replay_signs F p x [] _ (by simp)]
    exact h x hx
  norm_num [success,hits,hp]

theorem cubic (α : Type) [Fintype α] [DecidableEq α] :
    Solves α ((Fintype.card α + 1) * (Fintype.card α ^ 2 + 1)) := by
  obtain ⟨F,hF⟩ := corrected_minimum (id : Finset α → Finset α) (fun _ => const 0)
  obtain ⟨p,hp⟩ := hF F (Subset.refl _)
  apply deterministic p
  intro x hx
  simpa using hp x [] (fun _ => const_supported _) (by simpa using hx)

theorem empty_ground (h : Fintype.card α = 0) : Solves α d := by
  apply deterministic (F := ∅) (.output ∅)
  intro x _ S
  have hS : S = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero ((card_le_univ _).trans h.le))
  rw [hS]
  exact le_rfl

end
end SFM.ValueTree.Affine
