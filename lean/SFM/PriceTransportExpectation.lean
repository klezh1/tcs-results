module

public import SFM.PriceTransportTicket

/-!
# Positive expectations for paid ticket policies

A paid ticket has an expectation law on any output alphabet. It
ignores outputs lacking a paid certificate, without requiring that
the mathematical output alphabet be finite.
-/

@[expose] public section
namespace SFM.PriceTransport
open Finset MeasuredSample Kernels PolicyTrace FiniteMenu.Simulation
open scoped Classical
noncomputable section

variable {Y : Type}

structure Expectation (m : (Y → ℝ) → ℝ) (E : Y → Prop) : Prop where
  const : ∀ c, m (fun _ => c) = c
  add : ∀ g k, m (fun y => g y + k y) = m g + m k
  scale : ∀ c g, m (fun y => c * g y) = c * m g
  mono : ∀ {g k}, (∀ y, E y → g y ≤ k y) → m g ≤ m k

namespace Expectation
variable {m : (Y → ℝ) → ℝ} {E : Y → Prop} (hm : Expectation m E)
include hm

theorem nonneg {g : Y → ℝ} (hg : ∀ y, E y → 0 ≤ g y) : 0 ≤ m g :=
  (hm.const 0).symm.trans_le (hm.mono hg)

theorem congr {g k : Y → ℝ} (he : ∀ y, E y → g y = k y) : m g = m k :=
  le_antisymm (hm.mono fun y hy => (he y hy).le) (hm.mono fun y hy => (he y hy).ge)

theorem bounded {g : Y → ℝ} {c : ℝ} (hg : ∀ y, E y → g y ≤ c) : m g ≤ c :=
  (hm.mono hg).trans_eq (hm.const _)

theorem sum {J : Type} (S : Finset J) (g : J → Y → ℝ) :
    m (fun y => ∑ j ∈ S, g j y) = ∑ j ∈ S, m (g j) := by
  induction S using Finset.induction_on with
  | empty => simp [hm.const]
  | @insert j S hj ih => simp only [sum_insert hj,hm.add,ih]

end Expectation

namespace Ticket
variable {Q I J : Type} [Fintype Q] {l : List Q} {q b : ℕ}
    (M : Menu Q I J) (x : Q → ℝ) {ok : List Q → Y → Prop}

theorem tree (p : MeasuredSample.Tree M Y l q b) (hp : Safe ok p) :
    Expectation (fun g => payoff M x g p) (fun y => ∃ l, ok l y) := by
  induction p with
  | output y =>
    exact ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun he => he y ⟨_,hp⟩⟩
  | query _ _ ih =>
    rw [Safe] at hp
    exact ih _ (hp _)
  | signal s _ ih =>
    rw [Safe] at hp
    have h := fun b => ih b (hp b)
    refine ⟨fun c => payoff_const M x c _, ?_, ?_, ?_⟩
    · intro g k
      simp only [payoff,mix,(h true).add,(h false).add]
      ring
    · intro c g
      simp only [payoff,mix,(h true).scale,(h false).scale]
      ring
    · intro g k he
      have hr := (M.ratio s.val).prob_bounds x
      exact add_le_add (mul_le_mul_of_nonneg_left ((h true).mono he) hr.1)
        (mul_le_mul_of_nonneg_left ((h false).mono he) (sub_nonneg.mpr hr.2))

variable {α : Type} [Fintype α] [DecidableEq α] {h : History α}
    {v : Goal α Y} {E : History α → Y → Prop} {f : Table α}

theorem expectation (hv : Timed h q b (Ticket E) v) (hf : IsSubmodular f) :
    Expectation (v f) (fun y => ∃ l, (Ticket E).paid l y) := by
  obtain ⟨F,hv⟩ := hv
  obtain ⟨p,hs,hp⟩ := hv F (Subset.refl _) h (List.Subset.refl _)
  rw [← funext (hp f hf)]
  exact tree (FiniteMenu.menu F) f _ (hs _)

end Ticket
end
end SFM.PriceTransport
