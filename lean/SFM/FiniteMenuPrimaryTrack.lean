module

public import SFM.FiniteMenuFootprint
public import SFM.RepairLattice
public import SFM.RestrictionAudit

/-!
# A folded profile in birth coordinates

Positions are in full mesh ticks and profile thresholds in half-ticks.
The two exterior pin states still make sense for negative and oversize
thresholds. New scores may split or merge any of the old quotient atoms.
-/

@[expose] public section
namespace SFM.FiniteMenu
open Finset Widths Folds RestrictionAudit
open scoped Classical
noncomputable section

structure PrimaryTrack (β ι : Type) (δ : ℝ) (N H : ℕ) where
  pos : β → ℕ
  label : Labels β ι
  q : ι → ℝ
  φ : ι → ℝ
  positive : 0 < δ
  pins : ∀ a b, label a = .inl b → pos a = if b then N else 0
  live : ∀ a i, label a = .inr i → q i = 2 * (pos a : ℝ) * δ
  range : ∀ i, 0 ≤ q i ∧ q i ≤ 2 * (N : ℝ) * δ
  narrow : ∀ i, |φ i| ≤ H * δ
  lattice : ∀ i, Repair.aligned 0 δ (q i) ∧ Repair.aligned 0 δ (φ i)

namespace PrimaryTrack

variable {β ι γ : Type} {δ : ℝ} {N H : ℕ} (A : PrimaryTrack β ι δ N H)

def score (b : Bool) : ι → ℝ := if b then A.q+A.φ else A.q-A.φ

def yes (b : Bool) (t : ℝ) (a : β) : Prop :=
  (A.label a).elim (fun c => c = true) (fun i => t ≤ A.score b i)

theorem limits (b : Bool) (i : ι) :
    A.q i - H*δ ≤ A.score b i ∧ A.score b i ≤ A.q i + H*δ := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (A.narrow i)
  cases b <;> simp only [score, Bool.false_eq_true, ↓reduceIte, Pi.sub_apply,
    Pi.add_apply] <;> constructor <;> linarith only [h₁,h₂]

theorem indexed [Fintype ι] {t : ℝ} (ht : t ∈ Repair.changes A.q A.φ) :
    ∃ k : ℤ, t = k*δ ∧ k ∈ Footprint.halo H 0 N := by
  have hp : ∃ b i, t = A.score b i ∧ Repair.aligned 0 δ t := by
    rcases mem_union.mp ht with h | h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact ⟨true,i,rfl,(A.lattice i).1.plus (A.lattice i).2⟩
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact ⟨false,i,rfl,(A.lattice i).1.minus (A.lattice i).2⟩
  obtain ⟨b,i,he,k,hk⟩ := hp
  rw [zero_add] at hk
  refine ⟨k,hk,?_⟩
  rw [Footprint.halo,mem_Icc,min_eq_left (Nat.zero_le _),max_eq_right (Nat.zero_le _)]
  obtain ⟨hl,hr⟩ := A.range i
  obtain ⟨h₁,h₂⟩ := A.limits b i
  constructor
  · have h : ((2*(0:ℤ)-H:ℤ):ℝ) * δ ≤ (k:ℝ) * δ := by
      push_cast
      linarith only [hl,h₁,he,hk]
    exact_mod_cast (mul_le_mul_iff_left₀ A.positive).mp h
  · have h : (k:ℝ) * δ ≤ ((2*(N:ℤ)+H:ℤ):ℝ) * δ := by
      push_cast
      linarith only [hr,h₂,he,hk]
    exact_mod_cast (mul_le_mul_iff_left₀ A.positive).mp h

theorem around {k : ℤ} (hk : k ∈ Footprint.halo H 0 N) (b : Bool) (a : β) :
    (A.yes b (k*δ) a → k ≤ 2*(A.pos a : ℤ)+H) ∧
    (¬ A.yes b (k*δ) a → 2*(A.pos a : ℤ)-H ≤ k) := by
  rw [Footprint.halo,mem_Icc] at hk
  rw [yes]
  cases hh : A.label a with
  | inl c =>
    rw [A.pins _ _ hh]
    cases c <;> simp <;> omega
  | inr i =>
    rw [Sum.elim_inr]
    obtain ⟨h₁,h₂⟩ := A.limits b i
    rw [A.live _ _ hh] at h₁ h₂
    constructor
    · intro ht
      have h : (k:ℝ) * δ ≤ ((2*(A.pos a:ℤ)+H:ℤ):ℝ) * δ := by
        push_cast
        linarith only [h₂,ht]
      exact_mod_cast (mul_le_mul_iff_left₀ A.positive).mp h
    · intro ht
      have h : ((2*(A.pos a:ℤ)-H:ℤ):ℝ) * δ ≤ (k:ℝ) * δ := by
        push_cast
        linarith only [h₁,not_le.mp ht]
      exact_mod_cast (mul_le_mul_iff_left₀ A.positive).mp h

variable [Fintype β] [Fintype ι] [DecidableEq ι]
    [Fintype γ] [DecidableEq γ] (ρ : Labels γ β)

def proj (S : Finset ι) := RestrictionAudit.expand ρ (RestrictionAudit.expand A.label S)

def corners (t : ℝ) :=
  Repair.four (A.proj ρ) (upperSet (A.q+A.φ) t) (upperSet (A.q-A.φ) t)

def stock := Repair.primary A.q A.φ (A.proj ρ)

theorem covered (t : ℝ) : A.corners ρ t ⊆ A.stock ρ :=
  Repair.primary_cover _ _ _ t

omit [Fintype γ] [DecidableEq γ] [DecidableEq ι] in
theorem cut (b : Bool) (t : ℝ) (a : β) :
    a ∈ RestrictionAudit.expand A.label (upperSet (A.score b) t) ↔ A.yes b t a := by
  rw [RestrictionAudit.mem_expand,yes]
  cases A.label a <;> simp [RestrictionAudit.selected]

end PrimaryTrack
end
end SFM.FiniteMenu
