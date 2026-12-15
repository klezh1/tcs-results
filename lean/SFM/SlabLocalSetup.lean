module

public import SFM.SlabLocalBill

/-!
# One deterministic plan for widths and exact minima at birth

The width tapes and the exact-minimum sample are both fixed from the
prior before the plan starts. The second plan runs after the first set
of queries. Its depth and distributional guarantee hold for that very
history. The total exceptional prior mass is charged once.
-/

@[expose] public section
namespace SFM.SlabLocal
open Finset Slab Kernels Resample Movement FiniteMenu FilterTail
open scoped Classical
noncomputable section

section Prefix
variable {Q A Y B : Type} {d : ℕ} (p : Transfer.Plan Q A Y d)

def prepend : (l : List Q) → Transfer.Plan Q A Y (d+l.length)
  | [] => p
  | q :: l => .query q fun _ => prepend l

theorem prepend_eq (obs : B → List Q → A) (x : B) (l h : List Q) :
    SignOracle.finish obs x h (prepend p l) =
      SignOracle.finish obs x (l.reverse ++ h) p := by
  induction l generalizing h with
  | nil => rfl
  | cons q l ih =>
    simp only [prepend,SignOracle.finish,ih,List.reverse_cons,List.append_assoc,
      List.singleton_append]

theorem prepend_paid (obs : B → List Q → A) (x : B) (l h : List Q) :
    ∀ q ∈ l, q ∈ (SignOracle.finish obs x h (prepend p l)).1 := by
  rw [prepend_eq]
  exact fun q hq => finish_contains obs x _ p q (List.mem_append_left _ (List.mem_reverse.mpr hq))

end Prefix

variable {n : ℕ} {α ι σ Ω : Type} [Fintype α] [Fintype ι] [Fintype σ]
  [Fintype Ω] [DecidableEq α] [DecidableEq ι]
  (ρ : RestrictionAudit.Labels (Fin n) α) (D : Layout α ι σ)
  {s : Budget.Scale} (L : Limits s n σ)
  (hm : ∀ z, (D.region z).card ≤ slabSize s) (M : Global n)
  (μ : Law Ω) (f : Ω → Finset (Fin n) → ℝ)

def tailBad (a : Ω) (U : Finset (Fin n)) :=
  tailCap s < (below (values (RestrictionAudit.birthLabels ρ D hm) (f a)) (f a U)).card

def bad (T : σ → List (Finset α)) (a : Ω)
    (_ : List (Finset (Fin n))) (v : Menu.Signs M.I) (U : Finset (Fin n)) : Prop :=
  ¬ Valid ρ D (f a) (fun z => (widths ρ D T M L.two v z).eval (f a)) ∨ tailBad ρ D hm f a U

structure Setup where
  tapes : σ → List (Finset α)
  depth : ℕ
  plan : Local.Tree M.target (Finset (Fin n)) depth
  cost : (depth : ℝ) ≤ s.p 31999682
  known : ∀ h a,
    let z := SignOracle.finish (observe M.target) (f a) h plan
    Paid ρ D tapes z.1 ∧ z.2 ∈ z.1
  risk : ∀ h, prob μ.p (fun a =>
    let z := SignOracle.finish (observe M.target) (f a) h plan
    bad ρ D L hm M f tapes a z.1 (observe M.target (f a) z.1) z.2) ≤ 1 / (n:ℝ)^200

theorem risk_split {E G H : Ω → Prop} (h : ∀ o, E o → G o ∨ H o) :
    prob μ.p E ≤ prob μ.p G + prob μ.p H := by
  unfold prob
  rw [← sum_add_distrib]
  refine sum_le_sum fun o _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (μ.nonneg o)
  have ho := h o
  unfold flag
  split_ifs <;> norm_num
  tauto

theorem setup_nonempty (hf : ∀ o, IsSubmodular (f o)) :
    Nonempty (Setup ρ D L hm M μ f) := by
  obtain ⟨T,ht,hw⟩ := choose_tape ρ D s μ f hf L.count
  have hl := (M.family (β := Fin (slabSize s)) (by rw [Fintype.card_fin]; exact L.padding)).trans
    M.measured_in
  let p₀ := RestrictionAudit.birthLabels ρ D hm
  let l := (required ρ D T).toList
  obtain ⟨d,hd,p,hp⟩ := birth_sample hl p₀ μ f hf ∅ L.count
  have e (h : List (Finset (Fin n))) : (∅ : Finset (Fin n)) ∈ l.reverse ++ h :=
    List.mem_append_left _ (List.mem_reverse.mpr (mem_toList.mpr (mem_insert_self _ _)))
  have paid (h : List (Finset (Fin n))) (a : Ω) :
      Paid ρ D T (SignOracle.finish (observe M.target) (f a) h (prepend p l)).1 :=
    Paid.of_required fun q hq => prepend_paid p (observe M.target) (f a) l h q (mem_toList.mpr hq)
  refine ⟨T,_,prepend p l,L.assembled ρ D T ht hd,fun h a => ?_,fun h => ?_⟩
  · refine ⟨paid h a,?_⟩
    rw [prepend_eq]
    exact ((hp _ (e h)).1 a).1
  · let z := fun a => SignOracle.finish (observe M.target) (f a) h (prepend p l)
    let E := fun a => tailBad ρ D hm f a (z a).2
    have hE : prob μ.p E ≤ 1 / (2*s.n^200) := by
      dsimp only [E,z]
      simp only [prepend_eq]
      exact (hp _ (e h)).2.trans (tail_error s)
    refine (risk_split μ (G := fun a => ∃ j, ¬ Reaches ρ D j (T j) (f a))
      (H := E) ?_).trans ((add_le_add hw hE).trans ?_)
    · intro a ha
      rcases ha with ha|ha
      · left
        by_contra! hu
        exact ha (widths_valid ρ D T M L.two _ _ (paid h a) rfl hu)
      · exact .inr ha
    · rw [L.index]
      have hn : 0 < (n : ℝ) := by rw [← L.index]; exact zero_lt_one.trans_le s.one_le
      exact le_of_eq (by field_simp; ring)

def setup (hf : ∀ o, IsSubmodular (f o)) : Setup ρ D L hm M μ f :=
  Classical.choice (setup_nonempty ρ D L hm M μ f hf)

end
end SFM.SlabLocal
