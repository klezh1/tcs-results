module

public import SFM.PriceTransportQuotient

/-!
# A common family of pilots from clipped fields

For each consecutive level process every field and every bin before
advancing. Distances in an unsplit parent are bounded by the current
scale because all bins of the preceding level have been processed.
Each bin contributes one measured cut to the full cap.
-/

@[expose] public section
namespace SFM.PriceTransport
open Finset SlabSlack
open scoped Classical
noncomputable section

variable {α ι T K : Type*} {L B : ℕ} {D : T → T → ℝ}

/-- Fields are scaled to the range from zero to the number of bins.
At every level the scaled separation threshold is two. -/
structure Board (D : T → T → ℝ) (K : Type*) (L B : ℕ) where
  steps : 0 < L
  height : ℕ → ℝ
  pos : ∀ n, 0 < height n
  half : ∀ n, height (n+1) = height n / 2
  top : ∀ i j, D i j ≤ height 0
  floor : ∀ i j, i ≠ j → height L ≤ D i j
  y : Fin L × K → T → ℝ
  range : ∀ a i, 0 ≤ y a i ∧ y a i ≤ B
  lip : ∀ a i j, height a.1 * |y a i - y a j| ≤ B * D i j
  sep : ∀ (l : Fin L) i j, height (l.val+1) ≤ D i j → ∃ k, 2 ≤ |y (l,k) i - y (l,k) j|

namespace Board
variable [Fintype K]

abbrev total (K : Type*) [Fintype K] (L B : ℕ) := L * Fintype.card (K × Fin B)

def number : (Fin L × K × Fin B) ≃ Fin (total K L B) :=
  (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin _)).trans finProdFinEquiv

theorem number_mono {a b : Fin L × K × Fin B} (h : a.1 < b.1) :
    number a < number b := by
  change (finProdFinEquiv (a.1, (Fintype.equivFin _) a.2)).val <
    (finProdFinEquiv (b.1, (Fintype.equivFin _) b.2)).val
  rw [finProdFinEquiv_apply_val, finProdFinEquiv_apply_val]
  have hl := (Fintype.equivFin _ a.2).isLt
  have hm := Nat.mul_le_mul_left (Fintype.card (K × Fin B)) (show a.1.val + 1 ≤ b.1.val from h)
  rw [Nat.mul_succ] at hm
  dsimp only
  omega

variable (g : Board D K L B) (tile : ι → T) (t : ℝ)

def atBit (a : Fin L × K × Fin B) (i : ι) :=
  Bins.mask (g.y (a.1,a.2.1)) a.2.2 t (tile i)

def pilot : Pilot ι where
  len := total K L B
  mask n := if h : n < total K L B then g.atBit tile t (number.symm ⟨n,h⟩) else fun _ => false
  radius n := if h : n < total K L B then g.height (number.symm ⟨n,h⟩).1 else 1
  pos n h := by rw [dite_eq_left h]; exact g.pos _

@[simp] theorem mask_number (a : Fin L × K × Fin B) :
    (g.pilot tile t).mask (number a) = g.atBit tile t a := by
  simp only [pilot, Fin.isLt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]

@[simp] theorem radius_number (a : Fin L × K × Fin B) :
    (g.pilot tile t).radius (number a) = g.height a.1 := by
  simp only [pilot, Fin.isLt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]

variable (ht : 0 < t ∧ t ≤ 1)
include ht

omit [Fintype K] in
theorem close {i j : ι} (l : Fin L)
    (hs : ∀ (k : K) (b : Fin B), g.atBit tile t (l,k,b) i = g.atBit tile t (l,k,b) j) :
    D (tile i) (tile j) < g.height (l.val+1) := by
  by_contra! h
  obtain ⟨k,hk⟩ := g.sep l (tile i) (tile j) h
  exact hk.not_gt (Bins.close_abs ht (g.range (l,k)) (fun b hb => hs k ⟨b,hb⟩))

theorem fits : (g.pilot tile t).Fits (fun i j => D (tile i) (tile j)) := by
  intro n hn i j hs
  obtain ⟨a,ha⟩ := number.surjective (show Fin (total K L B) from ⟨n,hn⟩)
  have ha' : (number a).val = n := congrArg Fin.val ha
  rw [← ha', radius_number]
  rcases Nat.eq_zero_or_pos a.1.val with h | h
  · rw [h]
    exact g.top _ _
  let l : Fin L := ⟨a.1.val - 1, by omega⟩
  have he : a.1.val = l.val + 1 := by dsimp [l]; omega
  rw [he]
  apply le_of_lt
  apply g.close tile t ht l
  intro k b
  have hlt : (number (l,k,b)).val < n := by
    rw [← ha']
    exact number_mono (show l < a.1 from Nat.sub_lt h (by decide))
  simpa only [mask_number] using hs _ hlt

theorem separates (u : List ι) :
    Path.Separates (g.pilot tile t).mask u tile (g.pilot tile t).len := by
  intro i _ j _ hs
  by_contra h
  have hd := g.floor _ _ h
  cases L with
  | zero =>
    exact (Nat.lt_irrefl 0 g.steps).elim
  | succ L =>
    refine hd.not_gt (g.close tile t ht (Fin.last L) ?_)
    exact fun k b => by simpa only [mask_number] using hs _ (number (Fin.last L,k,b)).isLt

omit ht
variable [DecidableEq α] [Fintype T] [DecidableEq T]
    (A : ι → Finset α) (P : Finset α) (u : List ι) (f : Finset α → ℝ)

theorem cap_eq :
    (g.pilot tile t).cap A P u f = 2 * ∑ a : Fin L × K, ∑ b ∈ Finset.range B,
      g.height a.1 * Competitor.cutWidth (quotient A P u tile f)
        (Widths.upperSet (g.y a) ((b : ℝ)+t)) := by
  rw [Pilot.cap, ← Fin.sum_univ_eq_sum_range]
  congr 1
  let F (n : Fin (total K L B)) :=
    (g.pilot tile t).radius n * Pass.volume A P [u] ((g.pilot tile t).mask n) f
  refine Eq.trans (number.sum_comp F).symm ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type (fun a : Fin L × K =>
    ∑ b ∈ Finset.range B, g.height a.1 * Competitor.cutWidth (quotient A P u tile f)
      (Widths.upperSet (g.y a) ((b : ℝ)+t)))]
  refine sum_congr rfl fun l _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun b _ => ?_
  simp only [F, radius_number, mask_number]
  exact congrArg (g.height l * ·) (volume_mask A P u tile (g.y (l,k)) b t f)

def lottery := Bins.lottery g.y B

omit [DecidableEq T] in
theorem range_of_mem (h : t ∈ g.lottery.support) : 0 < t ∧ t ≤ 1 :=
  Bins.lottery_range _ _ h

theorem mean_cap (hD : ∀ i j, 0 ≤ D i j) :
    g.lottery.mean (fun t => (g.pilot tile t).cap A P u f) ≤
      2 * (Fintype.card (Fin L × K) : ℝ) * B * diameter D (quotient A P u tile f) := by
  let F (a : Fin L × K) (t : ℝ) :=
    ∑ b ∈ Finset.range B, g.height a.1 * Competitor.cutWidth (quotient A P u tile f)
      (Widths.upperSet (g.y a) ((b : ℝ)+t))
  have h : g.lottery.mean (fun t => (g.pilot tile t).cap A P u f) =
      2 * ∑ a, g.lottery.mean (F a) := by
    simp_rw [cap_eq]
    unfold Law.mean
    change (∑ t ∈ g.lottery.support, g.lottery.prob t * (2 * ∑ a, F a t)) = _
    rw [sum_comm (s := univ)]
    rw [mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [mul_left_comm, mul_sum]
  rw [h]
  have hm := sum_le_card_nsmul univ (fun a => g.lottery.mean (F a))
    (B * diameter D (quotient A P u tile f))
    (fun a _ => Bins.cost D (quotient A P u tile f) g.y B a (g.range a) hD
      (g.pos _).le (g.lip a))
  rw [card_univ, nsmul_eq_mul] at hm
  exact (mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)

end Board
end
end SFM.PriceTransport
