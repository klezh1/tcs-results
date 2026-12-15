module

public import SFM.PriceTransportSize
public import SFM.MeasuredSampleTimed

/-!
# Signal counts for measured sampling

In the following policies a finite choice uses at most one ratio
signal per entry. This includes a purely public phase choice.
-/

@[expose] public section
namespace SFM.PriceTransport
open Finset SlabSlack MeasuredSample
open scoped Classical
noncomputable section

variable {α β J I : Type} [Fintype α] [DecidableEq α] {h : History α}
    {q b : ℕ} {D : Decoder α β}

theorem timed_read {v : Goal α β} (l : History α) (hv : Timed (l ++ h) q b D v) :
    Timed h (q + l.length) b D v := by
  induction l generalizing q with
  | nil => simpa only [List.nil_append, List.length_nil, Nat.add_zero] using hv
  | cons a l ih =>
    rw [List.cons_append] at hv
    rw [List.length_cons, show q + (l.length + 1) = q+1+l.length by omega]
    exact ih (Timed.ask a hv)

theorem timed_pair {x y : I} {u : Table α → ℝ} (hu : Measured h u) :
    Timed h q b (reader α I) (fun f g => g ((x,y),u f)) := by
  obtain ⟨a,ha,hval⟩ := hu
  have hm := ha.map (fun c => ((x,y),c))
  refine (Timed.result (q := q) (D := reader α I) hm
    (fun _ hl f => ⟨trivial, FiniteMenu.support_mono (hval f).1 (fun _ hq => hl hq)⟩)).congr ?_
  intro f _ g
  exact congrArg (fun z => g ((x,y),z)) (hval f).2

namespace Choice

variable {w : J → Table α → ℝ} {S : Finset J}
    {v : J → Goal α β} {fallback : Goal α β}

theorem timed (hm : ∀ j ∈ S, Measured h (w j))
    (hn : ∀ f, IsSubmodular f → ∀ j ∈ S, 0 ≤ w j f)
    (hv : ∀ j ∈ S, Timed h q b D (v j)) (hz : Timed h q b D fallback) :
    Timed h q (b+S.card) D (select S w v fallback) := by
  induction S using Finset.induction_on with
  | empty => exact hz.congr fun _ _ _ => by simp [select]
  | @insert j S hj ih =>
    rw [card_insert_of_notMem hj, ← Nat.add_assoc]
    have hb := ih (fun i hi => hm i (mem_insert_of_mem hi))
      (fun f hf i hi => hn f hf i (mem_insert_of_mem hi))
      (fun i hi => hv i (mem_insert_of_mem hi))
    exact (Timed.ratio (hm j (mem_insert_self _ _)) (measured_sum hm)
      ((hv j (mem_insert_self _ _)).mono le_rfl (Nat.le_add_right _ _)) hb).congr
      fun f hf g => insert_eq hj f g (hn f hf)

theorem timed_rounded (μ : SlabSlack.Law J)
    (hv : ∀ j ∈ μ.support, Timed h q b D (v j)) :
    Timed h q (b+μ.support.card) D (fun f g => (rounded μ).mean (fun j => v j f g)) := by
  obtain ⟨k,hk⟩ := card_pos.mp (support_pos μ)
  let w (j : J) (_ : Table α) := (tokens μ j : ℝ)
  have hm : ∀ j ∈ μ.support, Measured h (w j) := fun j _ => Measured.nat h _
  have hn : ∀ f, IsSubmodular f → ∀ j ∈ μ.support, 0 ≤ w j f :=
    fun _ _ _ _ => Nat.cast_nonneg _
  refine (timed hm hn hv (hv k hk)).congr fun f _ g => ?_
  have ht : (∑ j ∈ μ.support, w j f) ≠ 0 := (total_pos μ).ne'
  rw [select, ite_eq_right ht, sum_div, Law.mean]
  exact sum_congr rfl fun _ _ => (div_mul_eq_mul_div _ _ _).symm

end Choice

namespace Mixture
variable [Fintype J] (d : J → PairDraw (Table α) I)
    (w M : J → Table α → ℝ) (x : I)
    (record : Table α → Tag d → ℕ)

theorem timed (hm : ∀ j, Measured h (weights w M j))
    (hn : ∀ f, IsSubmodular f → ∀ j, 0 ≤ weights w M j f)
    (hv : ∀ j, Timed h q b (reader α I) (branch d w M j)) :
    Timed h q (b + Fintype.card J) (reader α I) (mix d w M x record).payoff := by
  have hz := timed_pair (q := q) (b := b) (x := x) (y := x) (Measured.zero h)
  exact (Choice.timed (S := univ) (fun j _ => hm j) (fun f hf j _ => hn f hf j)
    (fun j _ => hv j) hz).congr fun f _ g => (payoff_select d w M x record f g).symm

end Mixture
end
end SFM.PriceTransport
