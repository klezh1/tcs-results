module

public import SFM.RepairStrips

/-!
# Sparse strip measurements at their actual query cost

The list of measured strips has length at most the available number of
ticks as well as the bound in terms of the number of supported labels.
The policy draws a strip with its true weight. Only the set difference
between this window's corner addresses and the existing history is paid.
-/

@[expose] public section
namespace SFM.Repair

open Finset Kernels FiniteMenu Folds
open scoped Classical
noncomputable section

variable {Q α ι : Type} {R : Finset ℝ} {a d l r c ε ζ : ℝ} {n k : ℕ}
  {q φ : α → ℝ} {S : List (ℝ × ℝ)}

private theorem strips_tally_one (h : Strips R a d ε l r S) :
    tally S (fun _ _ => 1) = r - l := by
  induction h with
  | nil => simp
  | cons _ _ ih => rw [tally_cons, ih]; ring

theorem window_tally_one (h : Window R q φ c ε a d S) :
    tally S (fun _ _ => 1) = d - a := by
  induction h with
  | run _ hs => exact strips_tally_one hs
  | join _ _ ih₁ ih₂ => rw [tally_append, ih₁, ih₂]; ring

theorem strip_count (hm : Mesh R a ζ n) (h : Window R q φ c ε a (tick a ζ n) S) :
    S.length ≤ n := by
  obtain ⟨t, ht⟩ := strip_ticks hm h
  have he : (S.length : ℝ) * ζ ≤ (n : ℝ) * ζ := by
    calc
      _ = ∑ _i : Fin S.length, ζ := by simp
      _ ≤ tally S (fun _ _ => 1) := by
        rw [tally_eq_sum]
        refine sum_le_sum fun i _ => ?_
        rw [mul_one, ← (ht i).1]
        exact le_mul_of_one_le_left hm.pos.le (by exact_mod_cast (ht i).2)
      _ = _ := by rw [window_tally_one h]; simp [Folds.tick]
  exact Nat.cast_le.mp ((mul_le_mul_iff_left₀ hm.pos).mp he)

theorem sparse_list (hm : Mesh R a ζ n) (hg : Grid R q φ)
    (D : Finset α) (hext : ∀ i ∉ D, φ i = c) (hbound : ∀ i, |φ i| ≤ c)
    {x : ℝ} (hx : x ∈ R) (hl : x - a ≤ 2 * c) (hr : tick a ζ n - x ≤ 2 * c)
    (hk : 0 < k) (hε : 0 ≤ ε) (hacc : 1 ≤ ε * (k : ℝ)) :
    ∃ S, Window R q φ c ε a (tick a ζ n) S ∧
      S.length ≤ min n ((2 * D.card + 2) * (4 * k * (Nat.clog 2 n + 1) + 1)) := by
  obtain ⟨S, hS, hu⟩ := hm.window hg D hext hbound hx hl hr hk hε hacc
  exact ⟨S, hS, le_min (strip_count hm hS) hu⟩

theorem rescale_choice [Fintype ι] (w : ι → ℝ) (g : Option ι → ℝ)
    (z : ℝ) (hz : 0 < z) :
    (if 0 < ∑ i, w i then (∑ i, w i * g (some i)) / ∑ i, w i else g none) =
    if 0 < ∑ i, z * w i then (∑ i, z * w i * g (some i)) / ∑ i, z * w i else g none := by
  simp only [mul_assoc, ← mul_sum, mul_pos_iff_of_pos_left hz, mul_div_mul_left _ _ hz.ne']

variable [Fintype α] [DecidableEq α] [DecidableEq Q]

def stripAddresses (proj : Finset α → Q) (q φ : α → ℝ) (S : List (ℝ × ℝ)) :=
  readings proj (leftMask q φ S) (rightMask q φ S)

theorem strip_card (proj : Finset α → Q) (q φ : α → ℝ) (S : List (ℝ × ℝ)) :
    (stripAddresses proj q φ S).card ≤ 4 * S.length := by
  simpa only [Fintype.card_fin, stripAddresses] using
    readings_card proj (leftMask q φ S) (rightMask q φ S)

theorem strip_cost (proj : Finset α → Q) (q φ : α → ℝ) (S : List (ℝ × ℝ)) (h : List Q) :
    (fresh h (stripAddresses proj q φ S)).length ≤ 4 * S.length := by
  rw [fresh_length]
  exact (card_le_card sdiff_subset).trans (strip_card proj q φ S)

def actualWeight (f : Finset α → ℝ) (q φ : α → ℝ) (S : List (ℝ × ℝ)) (i : Fin S.length) :=
  ((S.get i).2 - (S.get i).1) * measured f q φ (S.get i).1 (S.get i).2

theorem strip_choice [Fintype Q] (proj : Finset α → Q)
    (hm : Mesh R a ζ n) (hS : Window R q φ c ε a (tick a ζ n) S)
    {F : Finset (Form Q)} (hf : profileStock Q n n ⊆ F) (h : List Q) :
    ∃ p : Policy Q (Menu.Signs ↥F) (Option (Fin S.length)) (menu F).Label h
        (0 + (fresh h (stripAddresses proj q φ S)).length) (Fintype.card (Fin S.length)),
      ∀ (w : Q → ℝ) (off : ℝ), IsSubmodular (fun A => w (proj A) - off) →
        ∀ g : Option (Fin S.length) → ℝ,
          let f := fun A => w (proj A) - off
          let b := tally S (measured f q φ)
          Simulation.payoff (menu F) w g p =
            if 0 < b then (∑ i, actualWeight f q φ S i * g (some i)) / b else g none := by
  obtain ⟨t, ht⟩ := strip_ticks hm hS
  let A := leftMask q φ S
  let B := rightMask q φ S
  let k := fun i => (t i).val
  have hx : masses (weights proj A B k) ⊆ F :=
    (profile_mem proj A B k (fun i => Nat.le_of_lt_succ (t i).isLt)
      (by simpa only [Fintype.card_fin] using strip_count hm hS)).trans hf
  refine ⟨readAndChoose proj A B k h hx, ?_⟩
  intro w off hw g
  let f := fun U => w (proj U) - off
  let m := fun i => (k i : ℝ) * gap f (A i) (B i)
  have he (i : Fin S.length) : ζ * m i = actualWeight f q φ S i := by
    dsimp only [m, k]
    rw [← mul_assoc, mul_comm ζ, (ht i).1]
    rfl
  have hb : tally S (measured f q φ) = ∑ i, actualWeight f q φ S i :=
    tally_eq_sum S (measured f q φ)
  refine (readAndChoose_payoff proj A B k h hx w off hw g).trans ?_
  refine (rescale_choice m g ζ hm.pos).trans ?_
  simp only [he, hb, f]

end
end SFM.Repair
