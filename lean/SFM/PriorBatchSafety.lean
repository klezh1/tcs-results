module

public import SFM.PriorBatchClean
public import SFM.FilterBirthRule

/-!
# Error budget on a public archive

The three sources of analytical loss have different clocks.
Permanent equalities are paid for by decreasing dimension. Graph and
fixed-bit loads are charged once for the whole adaptive run. All other
failures are integrated at the start of the fresh experiment.
-/

@[expose] public section
namespace SFM.InformationCost.Macro
open Finset Prior Movement Budget
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y ι B σ τ : Type} {S : List Q → Type}
    [Fintype B] [Fintype ι] {T t : ℕ}
    (P : Kernels.Problem Ω Code Q A R Y S) (M : Macro ι Q R Y B σ τ S)
    (π : Kernels.Law Ω ι) (z : σ)

open RestrictionAudit
variable {n C : ℕ} {ε : Type} [Fintype R]
    (D : Source ι Q σ ε) (s : Scale) (X : ι → Finset (Fin n))
    (I : ℕ → State ι Q σ → Prop)
    (select : State ι Q σ → Prop) (dim : State ι Q σ → ℕ)
    (alarm : State ι Q σ → ι → List (Letter R B) → Prop)

theorem prob_or {α : Type} [Fintype α] (μ : Resample.Law α) (E F : α → Prop) :
    prob μ.p (fun a => E a ∨ F a) ≤ prob μ.p E + prob μ.p F := by
  unfold prob
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro a _
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (μ.nonneg a)
  by_cases he : E a <;> by_cases hf : F a <;> simp [flag,he,hf]

def graphFault (T : ℕ) (a : Point ι R B T) : Prop :=
  ∃ t, t ≤ T ∧ FilterBirth.fails (M.history P π z T)
    (RelativeGain.bits Prod.fst (bits X)) Sum.inl s n t a

/-- A local classification of the guards on complete batches. -/
def authorized (T : ℕ) : Prop :=
  ∀ t, t < T → ∀ r : State ι Q σ, I t r → ∀ hr : r.positive,
    let p := M.offer r hr
    ∀ w : List (Letter R B), w.length = p.length →
    ∀ i, 0 < (p.last P π.sample r w).weight i →
      ¬ FilterBirth.atNode (bits X) Sum.inl s n D r i → ¬ alarm r i w →
      (select r → ¬ (p.first r).fault i) → p.passes r w

theorem no_rejection (initial : I 0 (State.initial π z))
    (h : M.maintains P π.sample False I T) (hs : D.stores P π.sample M z)
    (allow : M.authorized P π D s X I select alarm T)
    (a : Point ι R B T) (ha : 0 < (M.history P π z T).μ.p a)
    (hn : ¬ (M.graphFault P π z s X T a ∨ M.spoiled P π z alarm a))
    (hi : ∀ t < T, ¬ (M.rule P π.sample).lossesAt P π (.ready z)
      (Ordinary.selected select) t a) :
    ¬ (M.rule P π.sample).rejected P π (.ready z) a := by
  refine M.survived P π z I initial h a ha ?_
  intro t ht r he hr hu hl
  let p := M.offer r hu
  let w := ((List.ofFn a.2).drop t).take p.length
  have hf : t + p.length ≤ T := (h t ht r hr hu).1
  have hw : w.length = p.length := by
    simp only [w, List.length_take, List.length_drop, List.length_ofFn, min_eq_left
      (show p.length ≤ T - t by omega)]
  dsimp only
  intro hx
  refine allow t ht r hr hu w hw _ hx ?_ ?_ ?_
  · intro hbad
    have hh := FilterBirth.replay_node P π z (bits X) Sum.inl s n T D M hs
      ((List.ofFn a.2).take t) r he hu a ht.le rfl
    exact hn (.inl ⟨t,ht.le,hh.mpr hbad⟩)
  · exact fun hb => hn (.inr ⟨t,ht,r,he,hu,hb⟩)
  · intro hsel hbad
    apply hi t ht
    refine ⟨⟨hl,?_⟩,?_⟩
    · change Ordinary.selected select (M.node P π z T t a)
      rw [he]
      exact hsel
    · change ((M.rule P π.sample).step (M.node P π z T t a)).action.fault a.1
      rw [he,M.step P π.sample _ hu]
      exact hbad

theorem guard_bound (bounds : Bounds s (Index n) n C (horizon (Index n) T))
    (initial : I 0 (State.initial π z)) (h : M.maintains P π.sample False I T)
    (hs : D.stores P π.sample M z)
    (hd : (dim (State.initial π z) : ℝ) ≤ s.n)
    (debit : M.increments P π I (fun r => (dim r : ℝ)) (fun r => -flag select r) T)
    (eligible : ∀ t, t < T → ∀ r, I t r → ∀ hr : r.positive, select r →
      Ordinary.Eligible s X r hr (M.offer r hr))
    {δ : ℝ} (hδ : 0 ≤ δ) (tail : T * δ ≤ 1 / 64)
    (hc : M.calibrated P π alarm I T δ)
    (allow : M.authorized P π D s X I select alarm T) :
    prob (M.history P π z T).μ.p ((M.rule P π.sample).rejected P π (.ready z))
      ≤ 1 / 20 + s.p (-32) := by
  let μ := (M.history P π z T).μ
  let A := M.graphFault P π z s X T
  let B' := M.spoiled P π z (T := T) alarm
  refine (M.rule P π.sample).guard_cost P π (.ready z) (Ordinary.selected select) s
    ((M.attempts_avg P π z I select dim initial h debit).trans hd)
    (Ordinary.risk select s X P M π z I initial h eligible) (fun a => A a ∨ B' a) ?_
    (M.no_rejection P π z D s X I select alarm initial h hs allow)
  have hA : prob μ.p A ≤ s.p (-2) := FilterBirth.all_visits (M.history P π z T)
    (RelativeGain.bits Prod.fst (bits X)) Sum.inl bounds
  have hB : prob μ.p B' ≤ T * δ := M.spoiled_le P π z alarm I hδ initial h hc
  exact (prob_or μ A B').trans
    ((add_le_add (hA.trans (s.small (by decide))) (hB.trans tail)).trans (by norm_num))

end
end SFM.InformationCost.Macro
