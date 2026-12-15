module
public import SFM.RelativeGainChannel
public import SFM.LiveProgressRelative

/-!
# A public lottery over the finite experiment menu

All ordinary launch rows, including the erased rows, are included in
the decreases. It suffices to compare each possible setting against a
menu experiment. The retained law is only used to interpret the report.
-/

@[expose] public section
namespace SFM.RelativeGain
open Finset Resample Movement LiveProgress PressureAssembly
open scoped Classical
noncomputable section

variable {E S Ω V Y D L U : Type*} [Fintype S] [Nonempty S]
    (T : Tests E) (p : Law S)

theorem tested_avg (g : S → ℝ) {Q c : ℝ} (h : ∀ i, T.tested Q (g i))
    (hc : c ≤ avg p g) : T.tested Q c := by
  obtain ⟨i, _, hi⟩ := exists_max_image univ g univ_nonempty
  have hg := avg_mono p (f := g) (g := fun _ => g i) fun j _ => hi j (mem_univ j)
  rw [avg_const] at hg
  obtain ⟨ν, hν, hcost⟩ := h i
  exact ⟨ν, hν, hc.trans (hg.trans hcost)⟩

variable [Fintype Ω] [Fintype V] [Fintype U] [Fintype L]
    {Z : U → Type*} [∀ l, Fintype (Z l)]
    (μ : Law Ω) (q : S → Law V) (π : V → Ω)
    (h : ∀ i, Projects μ (q i) π)
    (t : S → V → Y) (u : S → V → D) (X : L → Ω → Bool) (R : Records Ω U Z)

include h in
theorem tested_mixture {b n Q : ℝ} (hb : 0 < b) (hn : 0 < n)
    (hr : ∀ i x y, u i x = u i y → t i x = t i y)
    (hm : ∀ i, T.tested Q (decrease (q i) (u i) (bits π X) (pull π R) b n)) :
    T.tested Q (decrease (combine p q) (fun x => t x.1 x.2)
      (bits (fun x => π x.2) X) (pull (fun x => π x.2) R) b n) := by
  apply tested_avg T p _ hm
  rw [← combine_decrease μ p q π h u X R b n]
  refine decrease_le _ _ _ ?_ _ _ hb hn
  rintro ⟨i, x⟩ ⟨j, y⟩ he
  simp only [disclose, Prod.mk.injEq] at he
  obtain ⟨rfl, e⟩ := he
  exact hr _ x y e

variable {ι α β κ : Type*} [DecidableEq α]
    {F : Tables β α ι κ} {G : Ω → Prop} {row : Ω → β}

theorem SameBits.project {μ : Law Ω} {ν : Law V} {π : V → Ω}
    (hp : Projects μ ν π) {X : α → Ω → Bool}
    (he : SameBits (μ := μ) (G := G) (row := row) (F := F) X) :
    SameBits (μ := ν) (G := fun x => G (π x)) (row := fun x => row (π x))
      (F := F) (bits π X) :=
  fun x hx hg => he (π x) (hp.positive hx) hg

end
end SFM.RelativeGain
