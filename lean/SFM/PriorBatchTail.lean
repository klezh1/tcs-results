module

public import SFM.PriorBatchLaw
public import SFM.InformationCostBoundaries
public import SFM.Exclusion

/-!
# Union bound for the trials actually performed

The bad event may depend jointly on the hidden row and the batch tape.
It need not be an observable of the physical plan.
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

open Resample Information RelativeGain
variable [Fintype R]
    (alarm : State ι Q σ → ι → List (Letter R B) → Prop)
    (I : ℕ → State ι Q σ → Prop)

/-- Failure event for a batch starting at a particular tick. -/
def spoil (t : ℕ) (a : Point ι R B T) : Prop :=
  ∃ r : State ι Q σ, M.node P π z T t a = start r ∧ ∃ hr : r.positive,
    alarm r a.1 (((List.ofFn a.2).drop t).take (M.offer r hr).length)

def spoiled (a : Point ι R B T) : Prop := ∃ t < T, M.spoil P π z alarm t a

def calibrated (T : ℕ) (δ : ℝ) :=
  ∀ t, t < T → ∀ r, I t r → ∀ hr : r.positive,
    M.report P π r hr (fun i => flag (alarm r i)) ≤ δ

theorem spoil_le (ht : t < T) {δ : ℝ} (hd : 0 ≤ δ)
    (initial : I 0 (State.initial π z)) (h : M.maintains P π.sample False I T)
    (hc : M.calibrated P π alarm I T δ) :
    prob (M.history P π z T).μ.p (M.spoil P π z alarm t) ≤ δ := by
  let H := M.history P π z T
  let μ := H.μ
  let τ' := H.info t
  let E := M.spoil P π z (T := T) alarm t
  rw [← avg_prob H.μ τ' E]
  conv_rhs => rw [← avg_const μ δ]
  refine avg_mono μ ?_
  intro a ha
  have known {x : Point ι R B T} (hx : 0 < Resample.kernel μ τ' a x) :
      M.node P π z T t x = M.node P π z T t a := by
    have he : τ' x = τ' a := by
      by_contra hn
      simp [Resample.kernel, hn] at hx
    exact congrArg (M.here P π z) he
  by_cases hb : ∃ r, M.node P π z T t a = start r
  · obtain ⟨r,he⟩ := hb
    let F := M.rule P π.sample
    let l := (List.ofFn a.2).take t
    have hl : l.length = t := by simp [l, ht.le]
    have hp : (M.here P π z l).positive := F.read_positive P π (.ready z) a ht.le ha
    have hi : certified P π.sample False I T l.length (M.here P π z l) :=
      M.invariant P False I π z initial h l (hl.le.trans ht.le) hp (fun e => e.elim)
    change M.here P π z l = start r at he
    rw [he] at hp hi
    rw [hl] at hi
    have hr : r.positive := hp
    let f (i : ι) := flag (alarm r i)
    have hv := M.report_at P π z a ha r hr he (h t ht r hi hr).1 f
    refine le_trans (le_of_eq ?_) (hv.le.trans (hc t ht r hi hr))
    unfold prob posterior
    refine sum_congr rfl fun x _ => ?_
    rcases (kernel_nonneg μ τ' a x).eq_or_lt with hz | hx
    · change Resample.kernel μ τ' a x * _ = Resample.kernel μ τ' a x * _
      rw [← hz, zero_mul, zero_mul]
    have hr' := (known hx).trans he
    have heq : E x ↔ alarm r x.1 (((List.ofFn x.2).drop t).take (M.offer r hr).length) := by
      constructor
      · rintro ⟨r',he',hh,ha'⟩
        obtain rfl := start_inj (hr'.symm.trans he')
        exact ha'
      · exact fun h => ⟨r,hr',hr,h⟩
    change Resample.kernel μ τ' a x * flag E x = Resample.kernel μ τ' a x * f x.1 _
    simp only [flag, f, heq]
  · apply le_trans (le_of_eq ?_) hd
    refine sum_eq_zero fun x _ => ?_
    rcases (kernel_nonneg μ τ' a x).eq_or_lt with hz | hx
    · exact mul_eq_zero_of_left hz.symm _
    have hne : ¬ E x := by
      rintro ⟨r,hr,_⟩
      exact hb ⟨r,(known hx).symm.trans hr⟩
    change _ * flag E x = 0
    simp [flag, hne]

theorem spoiled_le {δ : ℝ} (hd : 0 ≤ δ)
    (initial : I 0 (State.initial π z)) (h : M.maintains P π.sample False I T)
    (hc : M.calibrated P π alarm I T δ) :
    prob (M.history P π z T).μ.p (M.spoiled P π z alarm) ≤ T * δ := by
  let μ := (M.history P π z T).μ
  let E := M.spoil P π z (T := T) alarm
  have hu := Exclusion.union_le μ (range T) E
  simp only [mem_range] at hu
  refine le_trans hu (le_trans (sum_le_sum (fun t ht =>
    M.spoil_le P π z alarm I (mem_range.mp ht) hd initial h hc)) ?_)
  simp

end
end SFM.InformationCost.Macro
