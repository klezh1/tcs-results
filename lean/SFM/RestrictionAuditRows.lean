module

public import SFM.RestrictionAuditStable
public import SFM.RelativeGainRows
public import SFM.PriceTransportChannel

/-!
# An actual row decoder for the positive retained support

The posterior of an ordinary public state can vanish on rows that
satisfy the hidden predicate. Those rows need not have the same paid
signs. Remove them before forming the retained law. No probability,
gain, distance, or flag on positive support changes.
-/

@[expose] public section
namespace SFM.RestrictionAudit

open Finset Movement Resample Budget
open scoped Classical
noncomputable section

variable {Ω L α : Type} [Fintype Ω] (μ : Law Ω) (G : Ω → Prop)

def trim (a : Ω) := G a ∧ 0 < μ.p a

theorem trim_prob : prob μ.p (trim μ G) = prob μ.p G := by
  unfold prob
  refine sum_congr rfl fun a _ => ?_
  rcases (μ.nonneg a).eq_or_lt with ha | ha
  · rw [← ha, zero_mul, zero_mul]
  · simp [flag, trim, ha]

theorem trim_gap (x y : Ω → Bool) : gap (trim μ G) x y μ.p = gap G x y μ.p := by
  rw [gap_eq, gap_eq, prob, prob]
  refine sum_congr rfl fun a _ => ?_
  rcases (μ.nonneg a).eq_or_lt with ha | ha
  · rw [← ha, zero_mul, zero_mul]
  · simp [flag, trim, ha]

theorem trim_distance (X : α → Ω → Bool) (i j : α) :
    RelativeGain.distance μ (trim μ G) X i j = RelativeGain.distance μ G X i j := by
  rw [RelativeGain.distance, RelativeGain.distance, trim_gap, trim_prob]

theorem trim_retained (f : Ω → ℝ) : retained μ (trim μ G) f = retained μ G f := by
  rw [retained, retained, trim_prob]
  unfold avg
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rcases (μ.nonneg a).eq_or_lt with ha | ha
  · rw [← ha, zero_mul, zero_mul]
  · simp [flag, trim, ha]

theorem trim_pos (h : 0 < prob μ.p G) : 0 < prob μ.p (trim μ G) := by
  rwa [trim_prob]

def supported (h : 0 < prob μ.p G) :=
  PriceTransport.Channel.restrict μ (trim μ G) (trim_pos μ G h)

theorem mem_supported (h : 0 < prob μ.p G) (a : Ω) :
    a ∈ (supported μ G h).support ↔ G a ∧ 0 < μ.p a := by
  simp [supported, PriceTransport.Channel.restrict, trim]

theorem trim_check {s : Scale} {n R t : ℕ} {X : L → Ω → Bool}
    {W : ℕ → Ω → ℝ} {E : ℕ → Ω → Prop} {label : α → L}
    (h : RelativeGain.Rows.Check s n R t μ X W E G label) :
    RelativeGain.Rows.Check s n R t μ X W E (trim μ G) label := by
  refine ⟨h.size, h.time, h.rows, ?_, ?_, ?_⟩
  · obtain ⟨b,hb⟩ := h.born
    exact ⟨b, fun i hi => (and_iff_left hi).trans (hb i hi)⟩
  · rw [trim_prob]
    exact h.limit
  · intro i j hn
    rw [trim_distance]
    exact h.distinct i j hn

namespace Epoch
variable {n R t : ℕ} {g : Ground n} (E : Epoch g Ω) (X : Ω → Finset (Fin n))

def address (i : Fin E.live.size) : Index n := g.origin (E.live.origin (.inr i))

omit [Fintype Ω] in
theorem address_eq (i : Fin E.live.size) : E.address i = E.restriction.origin (.inr i) :=
  (g.refine_origin E.live _).symm

omit [Fintype Ω] in
theorem address_bit (i : Fin E.live.size) (a : Ω) :
    bits X (E.address i) a = bits (birth g X) (E.live.origin (.inr i)) a :=
  (birth_bit _ _ _).symm

theorem active_distance (i j : Fin E.live.size) :
    RelativeGain.distance μ E.keep (fun i => bits X (E.address i)) i j =
    E.distance X μ (E.live.origin (.inr i)) (E.live.origin (.inr j)) := by
  have he (i) : bits X (E.address i) = bits (birth g X) (E.live.origin (.inr i)) :=
    funext (E.address_bit X i)
  simp only [RelativeGain.distance, he, distance, joint]

theorem denominator (s : Scale) : 1 / (s.n * s.p 64) = s.p (-32000064) := by
  rw [← s.unit, s.mul, div_eq_iff (s.positive _).ne', s.mul]
  exact s.pzero.symm

theorem rows {s : Scale} (hn : s.n = n) (ht : t ≤ R)
    (W : ℕ → Ω → ℝ) (erase : ℕ → Ω → Prop)
    (hw : ∀ a, μ.p a = W t a / ∑ b, W t b)
    (hb : ∃ b, ∀ a, 0 < μ.p a → (E.keep a ↔ ∀ j, b ≤ j → j ≤ t → ¬ erase j a))
    (ha : E.admitted μ s) (hs : E.Stable X μ s) :
    RelativeGain.Rows.Check s n R t μ (bits X) W erase (trim μ E.keep) E.address := by
  apply trim_check
  refine ⟨hn, ht, hw, hb, ha, ?_⟩
  intro i j hij
  rw [denominator, active_distance]
  exact hs _ _ (fun h => hij (Sum.inr.inj h))

end Epoch

end
end SFM.RestrictionAudit
