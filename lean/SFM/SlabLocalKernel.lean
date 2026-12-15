module

public import SFM.SlabLocalSelect
public import SFM.RelativeGainReport

/-!
# The conditional law of the reported slab and pair

Every ordinary row has a physical output law, including a row where the
calibrations used in the analysis need not hold. On a retained row all
positive outputs satisfy the maximization condition, and their slab
marginal is exactly the ratio of the paid widths.
-/

@[expose] public section
namespace SFM.SlabLocal
open Finset Slab Resample RelativeGain Movement MeasuredSample
open FiniteMenu FiniteMenu.Simulation
open scoped Classical
noncomputable section

section Output
variable {Y ι Z : Type} [Fintype ι] [Fintype Z] (p : Kernels.Law Y ι) (f : Y → Z)

def reportLaw : Law Z :=
  imageLaw ⟨p.weight,p.nonneg,p.total⟩ (fun i => f (p.sample i))

theorem reportLaw_mean (g : Z → ℝ) :
    p.mean (fun y => g (f y)) = avg (reportLaw p f) g :=
  image_projects (⟨p.weight,p.nonneg,p.total⟩ : Law ι) (fun i => f (p.sample i)) g

variable {Q I J : Type} [Fintype Q] {l : List Q} {q b : ℕ}
  (M : Kernels.Menu Q I J) (p₀ : Tree M Z l q b) {legal : (Q → ℝ) → Prop}
  (x : {x // legal x})

def outputLaw : Law Z :=
  reportLaw (PolicyTrace.trial (experiment M legal (fun _ _ => True)) x p₀)
    PolicyTrace.Trace.answer

theorem output_mean (g : Z → ℝ) :
    avg (outputLaw M p₀ x) g = payoff M x.val g p₀ :=
  (reportLaw_mean _ _ g).symm.trans (trial_payoff M legal (fun _ _ => True) x p₀ g)

end Output

variable {α ι σ β Ω : Type} [Fintype α] [Fintype ι] [Fintype σ]
  [DecidableEq α] [DecidableEq ι] [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β}
  {ν : SlabSlack.Law Ω} {V : Ω → Visit D r}

structure Correct (ν : SlabSlack.Law Ω) (V : Ω → Visit D r)
    (K : Ω → Law (Choice D)) : Prop where
  marginal : ∀ o ∈ ν.support, ∀ z,
    prob (K o).p (fun c => c.slab = z) = chance (V o) z
  wins : ∀ o ∈ ν.support, ∀ c, 0 < (K o).p c → c.wins (V o)

theorem correct_of_report (K : Ω → Law (Choice D))
    (h : ∀ o ∈ ν.support, ∃ c : σ → Choice D,
      (∀ z, 0 < (V o).L z → (c z).slab = z ∧ (c z).wins (V o)) ∧
      ∀ g : Choice D → ℝ, avg (K o) g = ∑ z, chance (V o) z * g (c z)) :
    Correct ν V K := by
  constructor
  · intro o ho z
    obtain ⟨c,hc,hg⟩ := h o ho
    change avg (K o) (flag (fun a => a.slab = z)) = _
    rw [hg,sum_eq_single z]
    · rcases ((V o).width_nonneg z).eq_or_lt with he|he
      · simp [chance,← he]
      · simp [flag,(hc z he).1]
    · intro t _ ht
      rcases ((V o).width_nonneg t).eq_or_lt with he|he
      · simp [chance,← he]
      · simp [flag,(hc t he).1,ht]
    · simp
  · intro o ho a ha
    obtain ⟨c,hc,hg⟩ := h o ho
    by_contra hn
    have he : (K o).p a = ∑ z, chance (V o) z * (if c z = a then 1 else 0) := by
      simpa [avg] using hg (fun i => if i = a then 1 else 0)
    apply ha.ne'
    rw [he]
    apply sum_eq_zero
    intro z _
    rcases ((V o).width_nonneg z).eq_or_lt with hz|hz
    · simp [chance,← hz]
    · have hne : c z ≠ a := fun h => hn (h ▸ (hc z hz).2)
      simp [hne]

variable {Q : Type} [Fintype Q] {s : Budget.Scale} {n : ℕ} {F : Finset (Kernels.Form Q)}
  {l : List Q} {legal : (Q → ℝ) → Prop}

theorem launch_choice (hn : Fintype.card α ≤ n) (hF : ForSlab.list Q n ⊆ F)
    (hs : 1024 ≤ s.p 1) (hm : ∀ z, ((D.region z).card : ℝ) ≤ 2*s.p 32000)
    (x : Ω → {x // legal x}) (φ : Finset α → Q)
    (hr : ∀ o ∈ ν.support, Realizes φ (x o).val (V o))
    (hc : ∀ o ∈ ν.support, ∀ z, Calibrated (V o) z)
    (hp : ∀ o ∈ ν.support, 0 < total (V o))
    (W : σ → Kernels.Form Q) (hw : masses W ⊆ F) (hl : ∀ z, (W z).Supported l)
    (he : ∀ o ∈ ν.support, ∃ a : ℝ, 0 < a ∧ ∀ z, (W z).eval (x o).val = a*(V o).L z) :
    ∃ p : Tree (menu F) (Choice D) l (allowance s) (Fintype.card σ),
      Correct ν V (fun o => outputLaw (menu F) p (x o)) := by
  have hν : ν.support.Nonempty := by
    apply nonempty_of_ne_empty
    intro hh
    have h := ν.mass
    rw [hh,sum_empty] at h
    exact zero_ne_one h
  obtain ⟨o,ho⟩ := hν
  obtain ⟨d⟩ := Choice.nonempty (V o) (hc o ho) (hp o ho)
  obtain ⟨p,hw'⟩ := measured_choice hn hF hs hm (fun i => (x i).val) φ V d W hw hl
  refine ⟨p,correct_of_report _ (fun i hi => ?_)⟩
  obtain ⟨a,ha,h⟩ := he i hi
  obtain ⟨c,hc',hg⟩ := hw' i (hr i hi) (hc i hi) (hp i hi) a ha h
  exact ⟨c,hc',fun g => (output_mean _ _ _ _).trans (hg g)⟩

end
end SFM.SlabLocal
