module

public import SFM.MeasuredSampleBuilds
public import SFM.BucketProgram

/-!
# Balanced public choices

Directly traversing every possible assignment to a bucket would spend
exponentially many binary choices on some branches. A balanced split
uses at most the ceiling of the logarithm of the number of assignments
and realizes the exact finite average. No table entry is queried.
-/

@[expose] public section
namespace SFM.MeasuredSample

open Finset Kernels FiniteMenu.Simulation SampleGrid
open scoped Classical
noncomputable section

variable {α β Ω Z : Type} [Fintype α] [DecidableEq α]
    {h : History α} {q b : ℕ} {D : Decoder α β} {v : Ω → Goal α β}
    {F : Forms α}

private def average (v : Ω → Goal α β) (s : Finset Ω) : Goal α β :=
  fun f g => (∑ a ∈ s, v a f g) / s.card

omit [Fintype α] [DecidableEq α] in
private theorem split_avg {s t : Finset Ω} (ht : t ⊆ s)
    (ht₀ : 0 < t.card) (he₀ : 0 < (s \ t).card) (f : Table α) (g : β → ℝ) :
    Program.fraction t.card s.card * average v t f g +
      (1 - Program.fraction t.card s.card) * average v (s \ t) f g = average v s f g := by
  have ht' : 0 < (t.card : ℝ) := Nat.cast_pos.mpr ht₀
  have he' : 0 < ((s \ t).card : ℝ) := Nat.cast_pos.mpr he₀
  have hs' : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (ht₀.trans_le (card_le_card ht))
  have ha := Program.mass_mul_fraction ht'.le (Nat.cast_le.mpr (card_le_card ht))
  have hb : s.card * (1 - Program.fraction t.card s.card) = ((s \ t).card : ℝ) := by
    rw [mul_sub, mul_one, ha, card_sdiff_of_subset ht, Nat.cast_sub (card_le_card ht)]
  unfold average
  rw [eq_div_iff hs'.ne', mul_comm, mul_add, ← mul_assoc, ha, mul_div_cancel₀ _ ht'.ne',
    ← mul_assoc, hb, mul_div_cancel₀ _ he'.ne', add_comm, sum_sdiff ht]

private theorem balanced_aux (hv : ∀ i, Implements h q b D (v i) F) (d : ℕ)
    (s : Finset Ω) (hs : 0 < s.card) (hd : s.card ≤ 2^d) :
    ∃ E, Implements h q (b+d) D (average v s) E := by
  induction d generalizing s with
  | zero =>
    obtain ⟨i, rfl⟩ := card_eq_one.mp (show s.card = 1 from le_antisymm hd hs)
    refine ⟨F, ?_⟩
    have he : average v {i} = v i := by
      funext f g
      simp [average]
    rw [he]
    exact hv i
  | succ d ih =>
    by_cases hle : s.card ≤ 2^d
    · obtain ⟨E, hE⟩ := ih s hs hle
      exact ⟨E, hE.widen (Subset.refl _) le_rfl (by omega)⟩
    obtain ⟨t, ht, hc⟩ := exists_subset_card_eq (le_of_not_ge hle)
    have ht₀ : 0 < t.card := hc ▸ Nat.two_pow_pos d
    have he₀ : 0 < (s \ t).card := by
      rw [card_sdiff_of_subset ht, hc]
      omega
    have he : (s \ t).card ≤ 2^d := by
      rw [card_sdiff_of_subset ht, hc]
      rw [Nat.pow_succ] at hd
      omega
    obtain ⟨E, hE⟩ := ih t ht₀ hc.le
    obtain ⟨A, hA⟩ := ih (s \ t) he₀ he
    obtain ⟨C, hC⟩ := (Measured.nat h t.card).coin (Measured.nat h s.card)
    refine ⟨C ∪ (E ∪ A), fun G hG l hl => ?_⟩
    obtain ⟨hC', hEA⟩ := union_subset_iff.mp hG
    obtain ⟨hE', hA'⟩ := union_subset_iff.mp hEA
    obtain ⟨r, hr⟩ := hC G hC' l hl
    obtain ⟨x, sx, hx⟩ := hE G hE' l hl
    obtain ⟨y, sy, hy⟩ := hA G hA' l hl
    refine ⟨fun z => .signal (r z) (fun a => if a then x z else y z),
      fun z => ?_, fun f hf g => ?_⟩
    · rw [Safe]
      intro a
      cases a
      · exact sy _
      · exact sx _
    · simp only [payoff, mix, hr, Bool.false_eq_true, ↓reduceIte, hx _ hf, hy _ hf]
      exact split_avg ht ht₀ he₀ f g

/-- Signal count for the public choice, in addition to the common
allowance of any selected child. -/
theorem Implements.uniform [Fintype Ω] [Nonempty Ω]
    (hv : ∀ i, Implements h q b D (v i) F) :
    ∃ E, Implements h q (b + Nat.clog 2 (Fintype.card Ω)) D
      (fun f g => Bucket.avg (fun a => v a f g)) E := by
  have ha := balanced_aux hv (Nat.clog 2 (Fintype.card Ω)) univ
    (by rw [card_univ]; exact Fintype.card_pos)
    (by rw [card_univ]; exact Nat.le_pow_clog (by decide) _)
  have he : average v univ = fun f g => Bucket.avg (fun a => v a f g) := by
    funext f g
    rw [average, Bucket.avg, card_univ]
  rw [he] at ha
  exact ha

theorem Compiles.uniform [Fintype Ω] [Nonempty Ω] (hv : ∀ i, Compiles h q D (v i)) :
    Compiles h q D (fun f g => Bucket.avg (fun a => v a f g)) := by
  obtain ⟨_, b, hF⟩ := family hv
  obtain ⟨E, hE⟩ := Implements.uniform hF
  exact ⟨E, _, hE⟩

theorem Builds.uniform [Fintype Ω] {R : Description α Z}
    {z : Table α → Z} {p : Table α → Ω → Program α Z}
    (hz : R h z) (hp : ∀ a, Builds h q R (fun f => p f a)) :
    Builds h q R (fun f => Bucket.uniform (z f) (p f)) := by
  cases isEmpty_or_nonempty Ω with
  | inl he =>
    have hempty : (univ : Finset Ω).toList = [] := by simp
    simp only [Bucket.uniform, hempty, Bucket.uniformList]
    exact done hz
  | inr hn =>
    intro β D d K hk
    simp only [Bucket.mean_uniform]
    exact Compiles.uniform (v := fun a f g => Program.mean f (fun c => K c f g) (p f a))
      fun a => hp a K hk

theorem Builds.uniform_fixed [Fintype Ω]
    {z : Z} {p : Table α → Ω → Program α Z}
    (hp : ∀ a, Builds h q Fixed (fun f => p f a)) :
    Builds h q Fixed (fun f => Bucket.uniform z (p f)) :=
  uniform (z := fun _ => z) ⟨z, rfl⟩ hp

end
end SFM.MeasuredSample
