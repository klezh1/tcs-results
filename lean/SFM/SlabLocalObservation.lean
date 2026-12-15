module

public import SFM.SlabLocalKernel
public import SFM.RelativeGainPrior

/-!
# Lifting the physical slab law to the ordinary input distribution

The experiment observes the chosen pair and its slab. Only the selection
law on retained rows is prescribed. The ordinary rows outside that event
stay in the entropy calculation with their actual conditional laws.
-/

@[expose] public section
namespace SFM.SlabLocal
open Finset Slab Resample RelativeGain Movement
open scoped Classical
noncomputable section

variable {α ι σ β Ω : Type} [Fintype α] [Fintype ι] [Fintype σ] [Fintype Ω]
  [DecidableEq α] [DecidableEq ι] [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β}
  {ν : SlabSlack.Law Ω} {V : Ω → Visit D r} {K : Ω → Law (Choice D)}
  {μ : Law Ω} {G : Ω → Prop} {hG : 0 < prob μ.p G}
  (hν : ν = PriceTransport.Channel.restrict μ G hG)

namespace Correct
variable (H : Correct ν V K)
include H hν

theorem cell (o : Ω) (ho : o ∈ ν.support) (z : σ) :
    prob (combine μ K).p (fun a => G a.1 ∧ a.1 = o ∧ a.2.slab = z) /
      prob (combine μ K).p (fun a => G a.1) = ν.prob o * chance (V o) z := by
  have hg : G o := by
    rw [hν] at ho
    exact (mem_filter.mp ho).2
  have he : ν.prob o = μ.p o / prob μ.p G := by rw [hν]; rfl
  rw [(combine_fst μ K).probability,he,← H.marginal o ho z,div_mul_eq_mul_div]
  apply congrArg (· / prob μ.p G)
  rw [prob,Fintype.sum_prod_type,sum_eq_single o]
  · simp [combine,flag,hg,prob,mul_sum]
  · intro i _ hi
    simp [flag,hi]
  · simp

def probe : Probe ν V (Ω × Choice D) (Choice D) where
  μ := combine μ K
  G a := G a.1
  τ := Prod.snd
  row := Prod.fst
  pick := id
  positive := hG.trans_eq ((combine_fst μ K).probability G).symm
  present _ _ h := Rows.support ν hν h
  sample := H.cell hν
  winner a ha h := H.wins _ (Rows.support ν hν h) a.2
    (pos_of_mul_pos_right ha (μ.nonneg a.1))

end Correct

def mark (V : Ω → Visit D r) (i : α) (o : Ω) : Bool := decide (i ∈ (V o).X)

structure Separation (s : Budget.Scale) (D : Layout α ι σ)
    (μ : Law Ω) (G : Ω → Prop) (X : α → Ω → Bool) : Prop where
  signal : ∀ c : Choice D,
    s.p (-31680000) / 2 * prob μ.p G ≤ gap G (X c.i.val) (X c.j.val) μ.p ∧
    gap G (X c.i.val) (X c.j.val) μ.p / 4 ≤
      prob μ.p (oriented G (X c.i.val) (X c.j.val) true)

variable {s : Budget.Scale} {L I : Type} [Fintype I] [Fintype L]
    {Z : L → Type} [∀ l, Fintype (Z l)] {R : Records Ω L Z} {X : I → Ω → Bool}
    {label : α → I}

omit [Fintype σ] [Fintype I] in
include hν in
theorem event_columns (hx : ∀ i o, o ∈ ν.support → mark V i o = X (label i) o)
    (i j : α) (e : Bool) : oriented G (mark V i) (mark V j) e =
      oriented G (X (label i)) (X (label j)) e := by
  funext o
  by_cases h : G o
  · rw [oriented,oriented,hx _ _ (Rows.support ν hν h),hx _ _ (Rows.support ν hν h)]
  · simp [oriented,h]

include hν in
theorem Correct.evidence (H : Correct ν V K)
    (hx : ∀ i o, o ∈ ν.support → mark V i o = X (label i) o)
    (hcov : ∀ i j, LocalCover μ R G (X (label i)) (X (label j)) (s.p 704000))
    (hsep : Separation s D μ G (fun i => X (label i))) :
    Evidence s (H.probe hν) (pull Prod.fst R) (bits Prod.fst X)
      (decrease (combine μ K) Prod.snd (bits Prod.fst X) (pull Prod.fst R)
        (s.p (-960000)) s.n) := by
  have hp := combine_fst μ K
  have he := event_columns hν hx
  have hg (i j : α) :
      gap G (mark V i) (mark V j) μ.p = gap G (X (label i)) (X (label j)) μ.p := by
    rw [gap,he,he]; rfl
  refine ⟨fun c => ?_,fun c => ?_,fun c => ?_,rfl⟩
  · refine hp.cover (X := mark V c.i.val) (Y₀ := mark V c.j.val) ?_
    unfold LocalCover
    simp only [hg,he]
    exact hcov _ _
  · change s.p _ / 2 * prob (combine μ K).p (fun a => G a.1) ≤
      gap (fun a => G a.1) (fun a => mark V c.i.val a.1) (fun a => mark V c.j.val a.1)
        (combine μ K).p
    rw [hp.probability,hp.gap_eq,hg]
    exact (hsep.signal c).1
  · change gap (fun a => G a.1) (fun a => mark V c.i.val a.1) (fun a => mark V c.j.val a.1)
        (combine μ K).p / 4 ≤ prob (combine μ K).p
        (fun a => oriented G (mark V c.i.val) (mark V c.j.val) true a.1)
    rw [hp.gap_eq,hg,hp.probability,he]
    exact (hsep.signal c).2

end
end SFM.SlabLocal
