module

public import SFM.RestrictionAuditSignedRoute
public import SFM.RestrictionAuditRows

/-!
# Reading all surviving labels

Include both fixed Boolean bits. This allows either fixed endpoint to
act as the dummy while preserving the decoding guarantee.
-/

@[expose] public section
namespace SFM.RestrictionAudit.Epoch
open Finset Movement Resample Budget
open scoped Classical
noncomputable section

variable {Ω : Type} [Fintype Ω] (μ : Law Ω)
  {n R t : ℕ} {g : Ground n} (E : Epoch g Ω) (X : Ω → Finset (Fin n))

theorem allDistance (i j : Index E.live.size) :
    RelativeGain.distance μ E.keep (fun i => bits X (E.restriction.origin i)) i j =
    E.distance X μ (E.live.origin i) (E.live.origin j) := by
  have he (i : Index E.live.size) :
      bits X (E.restriction.origin i) = bits (birth g X) (E.live.origin i) := by
    rw [show E.restriction.origin i = g.origin (E.live.origin i) from g.refine_origin E.live i]
    exact (funext (birth_bit X (E.live.origin i))).symm
  simp only [RelativeGain.distance, he, distance, joint]

theorem allRows {s : Scale} (hn : s.n = n) (ht : t ≤ R)
    (W : ℕ → Ω → ℝ) (erase : ℕ → Ω → Prop)
    (hw : ∀ a, μ.p a = W t a / ∑ b, W t b)
    (hb : ∃ b, ∀ a, 0 < μ.p a → (E.keep a ↔ ∀ j, b ≤ j → j ≤ t → ¬ erase j a))
    (ha : E.admitted μ s) (hs : E.Stable X μ s) :
    RelativeGain.Rows.Check s n R t μ (bits X) W erase (trim μ E.keep) E.restriction.origin := by
  apply trim_check
  refine ⟨hn, ht, hw, hb, ha, ?_⟩
  intro i j hij
  rw [denominator]
  exact (hs i j hij).trans_eq (E.allDistance μ X i j).symm

end
end SFM.RestrictionAudit.Epoch
