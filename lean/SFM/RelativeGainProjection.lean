module
public import SFM.RelativeGain

/-!
# Enlarging the launch space for an experiment

Different proposed tests may require different auxiliary sample spaces.
Only the image law on the initial states has to be the launch posterior.
At the end, equating the experimental gain to the actual stopped gain
requires agreement of the recorded partitions on positive states.
-/

@[expose] public section
namespace SFM.RelativeGain
open Finset Resample Movement Ticks Information
open scoped Classical
noncomputable section

variable {Ω V T Y A U L α : Type*} {Z : U → Type*} [Fintype Ω] [Fintype V]
  (μ : Law Ω) (ν : Law V) (π : V → Ω)

def Projects : Prop := ∀ f : Ω → ℝ, avg ν (fun x => f (π x)) = avg μ f

def pull (π : V → Ω) (R : Records Ω U Z) : Records V U Z :=
  ⟨fun l x => R.record l (π x), R.unit, R.positive⟩

def bits (π : V → Ω) (X : L → Ω → Bool) (i : L) (a : V) := X i (π a)

theorem LocalCover.mono {μ : Law Ω} {R : Records Ω U Z} {G : Ω → Prop}
    {X Y₀ : Ω → Bool} {C D : ℝ} (h : LocalCover μ R G X Y₀ C) (hCD : C ≤ D) :
    LocalCover μ R G X Y₀ D := by
  intro hg
  obtain ⟨l, hl, hr⟩ := h hg
  exact ⟨l, hl.trans (mul_le_mul_of_nonneg_left hCD hg.le), hr⟩

namespace Projects
variable {μ ν π} (p : Projects μ ν π)
include p

theorem probability (G : Ω → Prop) : prob ν.p (fun x => G (π x)) = prob μ.p G :=
  p (flag G)

theorem positive {x : V} (h : 0 < ν.p x) : 0 < μ.p (π x) := by
  have hx := p (fun a => if π x = a then 1 else 0)
  simp only [avg, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true] at hx
  rw [← hx]
  exact sum_pos' (fun i _ => by split <;> simp [ν.nonneg]) ⟨x, mem_univ _, by simpa using h⟩

theorem gap_eq (G : Ω → Prop) (X Y₀ : Ω → Bool) :
    gap (fun a => G (π a)) (fun a => X (π a)) (fun a => Y₀ (π a)) ν.p = gap G X Y₀ μ.p := by
  rw [Movement.gap_eq, Movement.gap_eq]
  exact p.probability (fun a => G a ∧ X a ≠ Y₀ a)

theorem distance_eq (G : Ω → Prop) (X : α → Ω → Bool) (i j : α) :
    distance ν (fun a => G (π a)) (bits π X) i j = distance μ G X i j := by
  rw [distance, distance, p.probability]
  exact congrArg (· / prob μ.p G) (p.gap_eq G (X i) (X j))

theorem cover {R : Records Ω U Z} {G : Ω → Prop} {X Y₀ : Ω → Bool} {C : ℝ}
    (h : LocalCover μ R G X Y₀ C) :
    LocalCover ν (pull π R) (fun a => G (π a)) (fun a => X (π a)) (fun a => Y₀ (π a)) C := by
  intro hp
  rw [p.gap_eq] at hp
  obtain ⟨l,hl,he⟩ := h hp
  refine ⟨l, ?_, fun o x y hx hy eq => he o (π x) (π y) (p.positive hx) (p.positive hy) eq⟩
  rw [p.gap_eq]
  exact hl

theorem covered {R : Records Ω U Z} {G : Ω → Prop} {X Y₀ : Ω → Bool} {C : ℝ}
    (h : LocalCover μ R G X Y₀ C) :
    Covered ν (complete ν (pull π R)) (fun a => G (π a))
      (fun a => X (π a)) (fun a => Y₀ (π a)) C :=
  RelativeGain.covered _ _ _ _ _ (p.cover h)

theorem entropy_eq [Fintype A] (r : Ω → A) :
    entropy (fun x => r (π x)) ν.p = entropy r μ.p := by
  have h (a : A) : lawOf (fun x => r (π x)) ν.p a = lawOf r μ.p a :=
    p.probability (fun x => r x = a)
  simp only [entropy, h]

theorem means_eq (X : L → Ω → Bool) : means (bits π X) ν.p = means X μ.p :=
  funext fun i => p.probability (fun x => X i x = true)

theorem posterior_eq (τ : Ω → T) (t : V → Y)
    (hs : ∀ x y, 0 < ν.p x → 0 < ν.p y → (t x = t y ↔ τ (π x) = τ (π y)))
    {a : V} (ha : 0 < ν.p a) (f : Ω → ℝ) :
    posterior ν t (fun x => f (π x)) a = posterior μ τ f (π a) := by
  have hsum (g : Ω → ℝ) : (∑ x with t x = t a, ν.p x * g (π x)) =
      ∑ x with τ x = τ (π a), μ.p x * g x := by
    have hp := p (fun x => if τ x = τ (π a) then g x else 0)
    simp only [avg, mul_ite, mul_zero] at hp
    rw [sum_filter, sum_filter, ← hp]
    refine sum_congr rfl fun x _ => ?_
    rcases (ν.nonneg x).eq_or_lt with hx | hx
    · simp [← hx]
    · rw [hs x a hx ha]
  have hm : mass ν t a = mass μ τ (π a) := by
    simpa only [mass, mul_one] using hsum (fun _ => 1)
  rw [Resample.posterior_eq, Resample.posterior_eq, hm, hsum]

variable [Fintype U] [∀ l, Fintype (Z l)] [Fintype L] (X : L → Ω → Bool)
    (R : Records Ω U Z) (b n : ℝ)

theorem energy_eq :
    energy (bits π X) (pull π R) b n ν.p = energy X R b n μ.p := by
  simp only [energy, pull, potential, p.entropy_eq, p.means_eq]

theorem posterior_energy (τ : Ω → T) (t : V → Y)
    (hs : ∀ x y, 0 < ν.p x → 0 < ν.p y → (t x = t y ↔ τ (π x) = τ (π y)))
    {a : V} (ha : 0 < ν.p a) :
    energy (bits π X) (pull π R) b n (kernel ν t a) =
      energy X R b n (kernel μ τ (π a)) := by
  let pa : Law Ω := ⟨kernel μ τ (π a), kernel_nonneg _ _ _, kernel_total _ _ (p.positive ha)⟩
  let qa : Law V := ⟨kernel ν t a, kernel_nonneg _ _ _, kernel_total _ _ ha⟩
  have h : Projects pa qa π := p.posterior_eq τ t hs ha
  exact h.energy_eq X R b n

theorem decrease_eq (τ : Ω → T) (t : V → Y)
    (hs : ∀ x y, 0 < ν.p x → 0 < ν.p y → (t x = t y ↔ τ (π x) = τ (π y))) :
    decrease ν t (bits π X) (pull π R) b n = decrease μ τ X R b n := by
  rw [decrease, decrease, p.energy_eq, ← p (fun a => energy X R b n (kernel μ τ a))]
  congr 1
  apply sum_congr rfl
  intro a _
  rcases (ν.nonneg a).eq_or_lt with ha | ha
  · rw [← ha, zero_mul, zero_mul]
  · exact congrArg (ν.p a * ·) (p.posterior_energy X R b n τ t hs ha)

theorem quiet (t : V → Y) (G : Ω → Prop) {r C B : ℝ} (hb : 0 < b) (hn : 0 < n)
    (hC : 0 ≤ C) (hz : 1 / 2 ≤ prob μ.p G) (hr : 1 - prob μ.p G ≤ r)
    (hB : decrease ν t (bits π X) (pull π R) b n ≤ B)
    (labels : α → L)
    (hcov : ∀ i j, LocalCover μ R G (X (labels i)) (X (labels j)) C) :
    ∃ W, Control ν t (fun a => G (π a)) (fun i => bits π X (labels i)) r (C * B) W := by
  rw [← p.probability] at hz hr
  exact RelativeGain.quiet ν t _ _ _ hb hn hC hz hr hB labels
    (fun i j => p.cover (hcov i j))

end Projects

/-- The actual gain of a selected experiment agrees with the candidate
gain when the simulation projects to exactly this ordinary joint law
and both records determine one another on its positive support. -/
theorem nodeDrop_project [Fintype L] [Fintype U] {H : History Ω T}
    {X : L → Ω → Bool} {N : ℕ} (d : U → ℝ) (J : ∀ l, Journal H X N (d l))
    (hd : ∀ l, 0 < d l) (b n : ℝ) (u v : Stop H) (hu : ∀ x, u.time x ≤ v.time x)
    {a : Ω} (ha : 0 < H.μ.p a) (trial : Ω → Y) (he : SameAt u v a trial)
    (t : V → A) (hp : Projects (startLaw u ha) ν π)
    (hs : ∀ x y, 0 < ν.p x → 0 < ν.p y → (t x = t y ↔ trial (π x) = trial (π y))) :
    Journal.nodeDrop d J b n u v a =
      decrease ν t (bits π X) (pull π (Journal.startRecords d J hd u)) b n := by
  rw [Journal.nodeDrop_eq d J hd b n u v hu ha trial he, hp.decrease_eq _ _ b n trial t hs]
  rfl

end
end SFM.RelativeGain
