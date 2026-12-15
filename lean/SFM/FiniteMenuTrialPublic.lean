module

public import SFM.FiniteMenuTrial
public import SFM.BaseFieldPublic

/-!
# A sign-determined public law for the trial experiment

The comparison weights are fixed. Each realized profile is represented
by the measured integral and by one affine form per supported piece.
Two such profiles with the same observed signs induce exactly the same
lottery. No division by an unobserved affine value is used to choose it.
-/

@[expose] public section
namespace SFM.FiniteMenu.Trial

open Finset Kernels SlabSlack BaseField
open scoped Classical
noncomputable section

variable {Q : Type} [Fintype Q] {X : Type*}
  {F G : Finset (Form Q)} {C : Finset ℚ} {d : ℕ} {b : Form Q} {Z : X → Form Q}
  {h : List Q} {x y : Q → ℝ} {μ : Law X} {P P' : Profile X}

structure Represents (μ : Law X) (b : Form Q) (Z : X → Form Q) (x : Q → ℝ)
    (P : Profile X) : Prop where
  law : P.μ = μ
  mass : b.eval x = P.b
  twice : ∀ t ∈ μ.support, (Z t).eval x = P.twice t

theorem public_congr (hg : menuForms F C d ⊆ G) (hb : b ∈ F)
    (hz : ∀ t ∈ μ.support, Z t ∈ F)
    (sb : b.Supported h) (sz : ∀ t ∈ μ.support, (Z t).Supported h)
    (hp : Represents μ b Z x P) (hp' : Represents μ b Z y P')
    (hd : P.Covers d) (hd' : P'.Covers d) (he : observe G x h = observe G y h) :
    P.publicDraw hd = P'.publicDraw hd' := by
  apply P.public_congr hd hd' (hp.law.trans hp'.law.symm)
  · intro t ht
    rw [hp.law] at ht
    rw [Profile.accept, Profile.accept, ← hp.mass, ← hp'.mass, ← hp.twice t ht, ← hp'.twice t ht]
    exact accept_congr hg hb (hz t ht) sb (sz t ht) he
  · intro t ht _
    rw [hp.law] at ht
    rw [Profile.p, Profile.p, ← hp.mass, ← hp'.mass, ← hp.twice t ht, ← hp'.twice t ht]
    exact activation_congr hg hb (hz t ht) sb (sz t ht) he

/-- The decoder is selected without fixing a table or requiring a profile
to exist on arbitrary unrealizable sign vectors. -/
theorem read_public (hg : menuForms F C d ⊆ G) (hb : b ∈ F)
    (hz : ∀ t ∈ μ.support, Z t ∈ F)
    (sb : b.Supported h) (sz : ∀ t ∈ μ.support, (Z t).Supported h) :
    ∃ read : Menu.Signs ↥G → Law X, ∀ (x : Q → ℝ) (P : Profile X),
      Represents μ b Z x P → ∀ hd : P.Covers d, read (observe G x h) = P.publicDraw hd := by
  let R (v : Menu.Signs ↥G) (w : (Q → ℝ) × Profile X) :=
    Represents μ b Z w.1 w.2 ∧ w.2.Covers d ∧ observe G w.1 h = v
  let read (v : Menu.Signs ↥G) : Law X :=
    if e : ∃ w, R v w then e.choose.2.publicDraw e.choose_spec.2.1 else μ
  refine ⟨read, fun x P hp hd => ?_⟩
  have e : ∃ w, R (observe G x h) w := ⟨(x,P),hp,hd,rfl⟩
  unfold read
  rw [dite_eq_left e]
  exact public_congr hg hb hz sb sz e.choose_spec.1 hp e.choose_spec.2.1 hd e.choose_spec.2.2

/-- The exact same public lottery of repeated trials works on every
compatible row, even when its energy and good-event witnesses differ. -/
theorem read_trials (hg : menuForms F C d ⊆ G) (hb : b ∈ F)
    (hz : ∀ t ∈ μ.support, Z t ∈ F)
    (sb : b.Supported h) (sz : ∀ t ∈ μ.support, (Z t).Supported h) (r : ℕ) :
    ∃ read : Menu.Signs ↥G → Law (Fin r → X),
      ∀ (x : Q → ℝ) (P : Profile X), Represents μ b Z x P → P.Covers d →
        ∀ (V : X → ℝ) (B : ℝ), 0 < B → (∀ t ∈ μ.support, 0 ≤ V t) → μ.mean V ≤ B →
          (read (observe G x h)).mean (P.failed d V B) ≤ (1 / 2 : ℝ) ^ r := by
  obtain ⟨read, hr⟩ := read_public hg hb hz sb sz
  refine ⟨fun v => trials (read v) r, fun x P hp hd V B hB hv hV => ?_⟩
  dsimp only
  rw [hr x P hp hd]
  apply P.public_amplified hd hB
  · rw [hp.law]
    exact hv
  · rw [hp.law]
    exact hV

end
end SFM.FiniteMenu.Trial
