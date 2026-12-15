module

public import SFM.MeasuredSampleTimedBuilds
public import SFM.MeasuredSampleUniform

/-!
# Balanced finite draws within a stated bit allowance
-/

@[expose] public section
namespace SFM.MeasuredSample

open Finset SampleGrid
open scoped Classical
noncomputable section

variable {α β Z Ω : Type} [Fintype α] [DecidableEq α]
    {h : History α} {q b m : ℕ} {D : Decoder α β} {v : Ω → Goal α β}

theorem Timed.uniform [Fintype Ω] [Nonempty Ω] (hs : Fintype.card Ω ≤ 2 ^ m)
    (hv : ∀ i, Timed h q b D (v i)) :
    Timed h q (b + m) D (fun f g => Bucket.avg (fun a => v a f g)) := by
  obtain ⟨_,hF⟩ := family hv
  obtain ⟨E,hE⟩ := Implements.uniform hF
  exact ⟨E,hE.widen (Subset.refl _) le_rfl (Nat.add_le_add_left (Nat.clog_le_of_le_pow hs) _)⟩

theorem TimedBuilds.uniform [Fintype Ω] {R : Description α Z}
    {z : Table α → Z} {p : Table α → Ω → Program α Z}
    (hs : Fintype.card Ω ≤ 2 ^ m) (hz : R h z)
    (hp : ∀ a, TimedBuilds h q b R (fun f => p f a)) :
    TimedBuilds h q (b + m) R (fun f => Bucket.uniform (z f) (p f)) := by
  cases isEmpty_or_nonempty Ω with
  | inl he =>
    have hempty : (univ : Finset Ω).toList = [] := by simp
    simp only [Bucket.uniform, hempty, Bucket.uniformList]
    exact done hz
  | inr hn =>
    intro β D d e K hk
    simp only [Bucket.mean_uniform]
    rw [show b + m + e = b + e + m by omega]
    exact Timed.uniform (v := fun a f g => Program.mean f (fun c => K c f g) (p f a))
      hs (fun a => hp a K hk)

theorem TimedBuilds.uniform_fixed [Fintype Ω] {z : Z} {p : Table α → Ω → Program α Z}
    (hs : Fintype.card Ω ≤ 2 ^ m)
    (hp : ∀ a, TimedBuilds h q b Fixed (fun f => p f a)) :
    TimedBuilds h q (b + m) Fixed (fun f => Bucket.uniform z (p f)) :=
  uniform (z := fun _ => z) hs ⟨z, rfl⟩ hp

namespace BitsBound

theorem finite {m d : ℕ} (h : m ≤ 2^d) : Fintype.card (Fin m) ≤ 2^d := by simpa

theorem index (m : ℕ) : Fintype.card (Fin m) ≤ 2^m := finite Nat.lt_two_pow_self.le

theorem subset [Fintype Ω] : Fintype.card (Finset Ω) ≤ 2^(Fintype.card Ω) := by simp

theorem assignment (Ω : Type) [Fintype Ω] [DecidableEq Ω] {m d : ℕ} (h : m ≤ 2^d) :
    Fintype.card (Ω → Fin m) ≤ 2^(Fintype.card Ω * d) := by
  rw [Fintype.card_fun, Fintype.card_fin, Nat.mul_comm, pow_mul]
  exact Nat.pow_le_pow_left h _

theorem bucket (L : ℕ) {i j : ℕ} (h : i ≤ j) :
    128 * L * 2^i ≤ 2^(7 + L + j) := by
  rw [pow_add, pow_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul (by decide) Nat.lt_two_pow_self.le)
    (Nat.pow_le_pow_right (by decide) h)

end BitsBound
end
end SFM.MeasuredSample
