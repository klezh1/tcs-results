module

public import SFM.InformationCostReady
public import SFM.FilterSlotCover

/-!
# The public history conditioned at birth

The law of an epoch is the ordinary law conditioned at its birth
transcript. A subsequent supported public prefix already determines
that transcript, so its row probabilities agree with those of the
unconditioned history at the same prefix.
-/

@[expose] public section
namespace SFM.InformationCost
open Finset Resample Movement Ticks Information RelativeGain FilterEpoch FilterSweep
open scoped Classical
noncomputable section

variable {Ω K ε L : Type*} [Fintype Ω] {H : History Ω K}
    (u : Stop H) {a : Ω} (ha : 0 < H.μ.p a)

def branch : History Ω K where
  μ := startLaw u ha
  info := H.info
  refines := H.refines

def later (t : ℕ) : Stop H where
  time x := max (u.time x) t
  known := by
    intro j x y he hj
    rw [u.known _ _ _ he ((le_max_left _ _).trans hj)]

theorem branch_support {x : Ω} (hx : 0 < (branch u ha).μ.p x) :
    0 < H.μ.p x ∧ u.view x = u.view a :=
  ⟨lt_of_le_of_ne (H.μ.nonneg _) fun h => hx.ne' (by
    simp only [branch, startLaw, kernel, ← h, zero_div, ite_self]), positive_view u hx⟩

theorem branch_kernel {x : Ω} (hx : 0 < (branch u ha).μ.p x)
    {t : ℕ} (ht : u.time a ≤ t) :
    kernel (branch u ha).μ ((branch u ha).info t) x = kernel H.μ (H.info t) x := by
  have htime (y : Ω) (hy : u.view y = u.view a) : (later u t).time y = t :=
    max_eq_right ((congrArg Prod.fst hy : u.time y = u.time a).le.trans ht)
  have he : SameAt u (later u t) a (H.info t) := by
    intro y z _ _ hy hz
    rw [Stop.view, Stop.view, htime _ hy, htime _ hz, Prod.mk.injEq]
    simp
  have h := kernel_at_start u (later u t) (fun _ => le_max_left _ _) ha _ he hx
  rw [Stop.row, htime x (branch_support u ha hx).2] at h
  exact h

variable (X : L → Ω → Bool) (n : ℕ) (erase : ε → Ω → Option ℕ)
    (e : ε) (awake : ℕ → Ω → Prop)
    (known : ∀ t x y, H.info t x = H.info t y → (awake t x ↔ awake t y))

def unremoved (t : ℕ) (x : Ω) := ∀ j, j ≤ t → erase e x ≠ some j

def visits : Timeline (branch u ha) X n where
  awake t x := u.time a ≤ t ∧ awake t x
  known t x y he := and_congr Iff.rfl (known t x y he)
  keep := unremoved erase e

theorem legal {N : ℕ}
    (hf : ∀ q, 0 < born (startLaw u ha) X q → 1 / (n : ℝ)^3 ≤ born (startLaw u ha) X q)
    (hr : ∀ t < N, ∀ x, 0 < (startLaw u ha).p x → u.time a ≤ t → awake t x →
      ∀ q, 9 / 10 * born (startLaw u ha) X q ≤ prob (kernel H.μ (H.info t) x)
        (FilterEpoch.split X q)) :
    Legal (visits u ha X n erase e awake known) N (fun x => erase e x ≠ none) := by
  refine ⟨hf, ?_, ?_, ?_⟩
  · intro t ht x hx h q
    rw [branch_kernel u ha hx h.1]
    exact hr t ht x hx h.1 h.2 q
  · intro x i j hij _ _ _ h k hk
    exact h k (hk.trans hij.le)
  · intro t _ x _ h he
    exact h fun _ _ => by simp [he]

end
end SFM.InformationCost
