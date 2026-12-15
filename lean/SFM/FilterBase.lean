module

public import SFM.FilterRepresentatives
public import SFM.BaseFieldMode

/-!
# The conditional matching premise of the two-sided probe

Only the surviving support is used. A probe row may name any such world,
and several probe rows may have the same physical minimizer.
-/

@[expose] public section
namespace SFM.FilterEpoch
open Finset Movement Resample Information Ticks Budget InformationCost Centering PressureAssembly
open scoped Classical
noncomputable section

variable {β Ω ι J K L T O I W : Type*} [Fintype Ω] [Fintype ι] [Fintype L]
  [Fintype J] [Fintype K] [DecidableEq β] {μ : Law Ω} {X : L → Ω → Bool}
  {lost : Ω → Prop} {s : Scale} {n C N : ℕ}
  {A : Cover μ X ι T lost} {p : Law Ω} {G : Ω → Prop} {z : Bool → L}
  {R : ∀ l : Levels n, Region A J K (unit l)}

theorem small_radius (s : Scale) : 1 / s.n^3 ≤ s.p (-32000065) := by
  rw [div_le_iff₀ (pow_pos (zero_lt_one.trans_le s.one_le) _), ← s.unit,
    pow_succ, sq, s.mul, s.mul, s.mul]
  exact s.pzero.symm.le.trans (s.mono (by decide))

theorem Certified.base (D : Certified s R p G) (B : Bounds s L n C N)
    (V : FilterBirth.Valid X z s n μ) (F : Tables O β I W) (U : Finset β)
    (e : β ↪ L) (d : β → β → ℝ)
    (hd : ∀ i j, g X p G (e i) (e j) ≤ d i j)
    (row : O → Ω) (hp : ∀ o, 0 < p.p (row o)) (hg : ∀ o, G (row o))
    (hx : ∀ o i, i ∈ F.X o ↔ X (e i) (row o) = true)
    {t : ℝ} (ht : s.p (-32000065) ≤ t) :
    BaseField.Crossings s F U d t (s.p 17) := by
  intro u hu o k hm
  have hr : 1 / (n : ℝ)^3 ≤ u := by
    rw [← B.actual]
    exact (small_radius s).trans (ht.trans hu)
  refine D.crossings V B.positive e d hd (row o) (hp o) (hg o) hr (U := U) ?_
  refine transport (Function.Embedding.refl β) ?_ hm U (fun _ h => h)
  intro i j h
  refine ⟨h.1, fun he => h.2 ?_⟩
  change X (e i) (row o) = X (e j) (row o) at he
  simp only [Posterior.bit, hx, he]

end
end SFM.FilterEpoch
