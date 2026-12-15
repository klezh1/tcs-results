module

public import SFM.LiveProgressMaximum
public import SFM.SlabLocalCharge

/-!
# Paying for mixtures of menu experiments

A finite lottery can select a different experiment from the finite list
on each draw. The allowance covers the selected experiment on every draw.
Because the choices are disclosed, the gain of the mixture is the average
of the individual gains. A lower bound on that average suffices here.
-/

@[expose] public section
namespace SFM.LiveProgress
open Finset Slab SlabSlack
noncomputable section

variable {E : Type*} {T : Tests E} {s : Budget.Scale}

namespace Tests

/-- The proposed observation is paid for by a nonempty lottery on the
menu. An extra observation may refine it and improve the gain. -/
def tested (T : Tests E) (Q g : ℝ) : Prop :=
  ∃ μ : SlabSlack.Law E, (∀ e ∈ μ.support, (T.allowance e : ℝ) ≤ Q) ∧ g ≤ μ.mean T.gain

theorem tested_single (e : E) {Q g : ℝ} (hc : (T.allowance e : ℝ) ≤ Q)
    (hg : g ≤ T.gain e) : T.tested Q g := by
  exact ⟨⟨{e}, fun _ => 1, fun _ _ => zero_le_one, by simp⟩,
    fun i hi => (mem_singleton.mp hi).symm ▸ hc, by simpa [SlabSlack.Law.mean]⟩

theorem tested_bound {Q g : ℝ} (hq : T.quiet s) (h : T.tested Q g) :
    g ≤ rate s * Q := by
  obtain ⟨μ, hc, hg⟩ := h
  exact hg.trans (T.quiet_bound s hq μ.support μ.prob id μ.nonneg μ.mass hc)

end Tests

variable {α ι σ β Ω I : Type*}
  [Fintype α] [Fintype ι] [Fintype σ] [DecidableEq α] [DecidableEq ι]
  [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β} {t : Scale ι}

namespace Frame
variable (A : Frame D r t Ω)

def SlabTest (s : Budget.Scale) (T : Tests E) : Prop :=
  ∃ (Q : ℕ) (gain : ℝ), T.tested Q gain ∧ SlabLocal.Test s t A.ν A.θ A.V Q gain

theorem slab_bound [Fintype I] {J : I → Type*} (S : ∀ i, A.Setting (J i))
    (h : A.Positive) (P : A.SlabTest s T) (hq : T.quiet s) :
    A.ν.nav A.θ A.slab ≤ s.p (-255679) * A.maximum s S := by
  obtain ⟨_, _, ht, hp⟩ := P
  exact SlabLocal.slab_charge hp h (Tests.tested_bound hq ht)
    (A.floor_le s S) (A.reference_le s S)

end Frame
end
end SFM.LiveProgress
