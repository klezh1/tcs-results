module

public import SFM.FiniteMenuPacketBook

/-!
# A single public action for primary, stored and fresh words

An old word may influence both the law and the failure predicate of
a fresh word. Four charges of n^48 cover those three stages and the
chosen calibration schedule together. No public action uses a ratio
signal or a table call.
-/

@[expose] public section
namespace SFM.FiniteMenu
open Finset SlabSlack Parameters
open scoped Classical
noncomputable section

variable {n k : ℕ} {M : Global n} {I J L Ω : Type} {ν : Law Ω}

namespace Parameters

theorem pilot_room (hn : 2 ≤ n) {a b c d : ℕ} (ha : a ≤ n^48) (hb : b ≤ n^48)
    (hc : c ≤ n^48) (hd : d ≤ n^48) : (a+(b+c))+d ≤ n^50 := by
  have hh : 4 ≤ n^2 := (by decide : 4 ≤ 2^2).trans (Nat.pow_le_pow_left hn _)
  exact (show _ ≤ 4*n^48 by omega).trans
    ((Nat.mul_le_mul_right _ hh).trans_eq (pow_add n 2 48).symm)

theorem pilot_tail (hn : 2 ≤ n) :
    (n:ℝ)^50 * error n ≤ reserve n / 4 := by
  have h₂ : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : (1:ℝ) ≤ n := (by norm_num : (1:ℝ) ≤ 2).trans h₂
  have h₄ : (4:ℝ) ≤ (n:ℝ)^2 :=
    (by norm_num : (4:ℝ) ≤ 2^2).trans (pow_le_pow_left₀ (by norm_num) h₂ _)
  have hp : (0:ℝ) < n := zero_lt_one.trans_le h₁
  unfold error reserve
  rw [le_div_iff₀ (by norm_num),mul_comm _ 4,← mul_assoc,← mul_div_assoc,
    mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_assoc,← pow_add]
  exact (mul_le_mul_of_nonneg_right h₄ (by positivity)).trans
    ((pow_add _ 2 _).symm.trans_le (pow_le_pow_right₀ h₁ (by decide)))

end Parameters

namespace Packet
variable {X : Type} {s : ℕ} (P : Packet M ν X s)

theorem guaranteed (hn : 2 ≤ n) (hs : s ≤ n^50) (hk : M.batchLetters ≤ k)
    (o : Ω) (ho : o ∈ ν.support) :
    (∑ j, (P.draw hs hk).law.p j * (if P.bad ((P.draw hs hk).decode j) o then 1 else 0)) ≤
      reserve n / 4 :=
  (P.draw_rate hs hk o ho).trans ((mul_le_mul_of_nonneg_right
    (show (s:ℝ) ≤ n^50 by exact_mod_cast hs) (error_nn _)).trans (pilot_tail hn))

end Packet

namespace Batch
variable [Fintype I] [Fintype J] [Fintype L]
    (P : Batch n I Ω M.letters ν) (Q : Batch n J Ω M.letters ν)
    (R : (J → Fin M.letters) → Batch n L Ω M.letters ν)

abbrev Word (M : Global n) (I J L : Type) :=
  Σ _ : I → Fin M.letters, Σ _ : J → Fin M.letters, L → Fin M.letters

def pilots : Packet M ν (Word M I J L) (Fintype.card I + (Fintype.card J + Fintype.card L)) :=
  P.packet.attach fun _ => Q.packet.attach fun j => (R j).packet

theorem pilots_safe {w : Word M I J L} {o : Ω}
    (h : ¬(P.pilots Q R).bad w o) :
    ¬ P.bad w.1 o ∧ ¬ Q.bad w.2.1 o ∧ ¬ (R w.2.1).bad w.2.2 o := by
  exact ⟨fun hp => h (Or.inl hp),fun hq => h (Or.inr (Or.inl hq)),
    fun hr => h (Or.inr (Or.inr hr))⟩

end Batch
end
end SFM.FiniteMenu
