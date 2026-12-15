module
public import SFM.RelativeGainChannel
public import SFM.PriceTransportChannel

/-!
# Retained rows for the cell channel

The channel uses a subtype of rows kept at launch. All expectations here
are over the ordinary law, restricted and renormalized on that event.
The lookup map outside the support has no effect on any identity.
-/

@[expose] public section
namespace SFM.RelativeGain.Rows
open Finset Resample Movement PressureAssembly
open scoped Classical
noncomputable section

variable {I T U Y α ι κ : Type*} (ν : SlabSlack.Law I)

theorem nonempty : ν.support.Nonempty := by
  apply nonempty_of_ne_empty
  intro he
  have h := ν.mass
  rw [he, sum_empty] at h
  exact zero_ne_one h

def lookup (x : I) : ↥ν.support :=
  if h : x ∈ ν.support then ⟨x, h⟩ else ⟨_, (nonempty ν).choose_spec⟩

theorem lookup_eq (x : ↥ν.support) : lookup ν x.val = x := by
  rw [lookup, dite_eq_left x.property]

theorem lookup_val {x : I} (h : x ∈ ν.support) : (lookup ν x).val = x := by
  rw [lookup, dite_eq_left h]

variable [Fintype I] {μ : Law I} {G : I → Prop} {hG : 0 < prob μ.p G}
  (hν : ν = PriceTransport.Channel.restrict μ G hG)

include hν

theorem support {x : I} (hx : G x) : x ∈ ν.support := by
  rw [hν]
  exact mem_filter.mpr ⟨mem_univ _, hx⟩

theorem kept (f : I → ℝ) : retained μ G f = ν.mean f := by
  rw [hν, retained, avg, SlabSlack.Law.mean, sum_div]
  simp only [PriceTransport.Channel.restrict, sum_filter]
  exact sum_congr rfl fun x _ => by by_cases h : G x <;> simp [flag, h, div_mul_eq_mul_div]

theorem on_row [Fintype Y] (C : Channel (↥ν.support) T U Y)
    (hc : ∀ o, C.prior o = ν.prob o) :
    OnRow μ G (lookup ν) C := by
  intro f
  rw [kept ν hν, SlabSlack.Law.mean, Channel.priorMean, ← sum_coe_sort]
  exact sum_congr rfl fun o _ => by rw [lookup_eq, hc]

theorem observed [DecidableEq α] (F : Tables (↥ν.support) α ι κ) (X : α → I → Bool)
    (hx : ∀ i x, x ∈ ν.support → Posterior.bit (F.X (lookup ν x)) i =
      flag (fun y => X i y = true) x) :
    SameBits (μ := μ) (G := G) (row := lookup ν) (F := F) X :=
  fun x _ h i => hx i x (support ν hν h)

theorem distances [DecidableEq α] (Y : I → Finset α) (X : α → I → Bool)
    (hx : ∀ i x, x ∈ ν.support → Posterior.bit (Y x) i =
      flag (fun y => X i y = true) x) (i j : α) :
    distance μ G X i j = ν.mean (fun x => Pressure.disagreement (Y x) i j) := by
  rw [← kept ν hν, distance, Movement.gap_eq, retained, prob, avg]
  apply congrArg (· / prob μ.p G)
  refine sum_congr rfl fun x _ => ?_
  by_cases hg : G x
  · rw [Pressure.disagreement, hx i x (support ν hν hg), hx j x (support ν hν hg)]
    cases hi : X i x <;> cases hj : X j x <;> simp [flag, hg, hi, hj]
  · simp [flag, hg]

end
end SFM.RelativeGain.Rows
