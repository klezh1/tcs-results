module

public import SFM.BaseFieldChange
public import SFM.BaseFieldChunks
import Mathlib.Tactic.Positivity

/-!
# A balanced tree on occupied positions

Split the list of nonempty ties at a power of two. There is one
individual-label pilot per leaf and at most the square of the number
of keys per internal node. At each depth the original residuals of
the occupied intervals sum to at most the root residual.
-/

@[expose] public section
namespace SFM.BaseField.Scene
open Finset Interleave PriceTransport Slots Runs
noncomputable section

variable {α ι B Z Z' : Type} [DecidableEq α] [Fintype B] [DecidableEq B] [Fintype Z]
    [Fintype Z'] [Nonempty Z] [Nonempty Z']
    {R : Scene α ι B Z} {P : Finset α} {l m : List ι} {f : Finset α → ℝ}
    {W : R.Witness Z'} {d i j : ℕ}

private theorem arithmetic {A B C x y z x' y' z' w : ℝ} (ha : 0 ≤ A)
    (hb : 0 ≤ B) (hc : 0 ≤ C) (hx : x + x' ≤ z) (hy : y + y' ≤ w)
    (hz : z' ≤ w) :
    A * x + B * y + (A * x' + B * y') + C * z' ≤ A * z + (B+C) * w := by
  linarith only [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb,
    mul_le_mul_of_nonneg_left hz hc]

theorem Sorted.join (hl : Sorted W P l d i) (hr : Sorted W (P ∪ cover R.atom l) m d j)
    (hs : R.Segment P (l ++ m)) (ho : R.Ordered (l ++ m)) (hk : 0 < i + j) :
    Sorted W P (l ++ m) (d+1) (i+j) := by
  obtain ⟨a,ha,hla,hia,hca⟩ := hl
  obtain ⟨b,hb,hlb,hib,hcb⟩ := hr
  obtain ⟨c,hc,hlc,hic,hcc⟩ := merge hs ho.split.2.2
  refine ⟨a ++ b ++ c,(ha.append hb).append hc,(hla.append hlb).join hlc,?_,?_⟩
  · rw [List.length_append,List.length_append]
    exact (Nat.add_le_add (Nat.add_le_add hia hib) hic).trans (R.callsAt_succ d i j hk)
  intro f hf
  obtain ⟨hdl,hql⟩ := hca f hf
  obtain ⟨hdr,hqr⟩ := hcb f hf
  obtain ⟨_,hdm,hqm⟩ := hcc f hf
  have hd := hdl.append hdr hla.perm hlb.perm
  refine ⟨hd.join hdm,?_⟩
  have he : R.costAt (d+1) = R.costAt d +
      ((R.keys.length ^ 2 : ℕ) : ℝ) * R.coefficient := by
    rw [costAt,costAt,Nat.cast_add,Nat.cast_one]
    ring
  rw [bill_append,bill_append,he]
  refine (add_le_add (add_le_add hql hqr) hqm).trans ?_
  exact arithmetic (tieCoefficient_nn W) (R.costAt_nn d)
    (mul_nonneg (Nat.cast_nonneg _) R.coefficient_nn)
    (hs.J_append W hf ho) (hs.append_bound hf) hd.decreases

theorem balanced (W : R.Witness Z') (hs : R.Stock) (d : ℕ) (r : List (List ι))
    (h : R.Segment P r.flatten) (ho : R.Ordered r.flatten)
    (hc : ∀ u ∈ r, constant (R.q ∘ R.label) u)
    (hd : r.length ≤ 2^d) : Sorted W P r.flatten d r.length := by
  induction d generalizing P r with
  | zero =>
    cases r with
    | nil => exact sorted_empty W _ _ _
    | cons u r =>
      have he : r = [] := by simpa using hd
      subst r
      simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at h ho ⊢
      have hu := hc u List.mem_cons_self
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hu.1
      exact sorted_tie W h hs hu.1 ⟨_,fun i hi => hu.2 i hi x hx⟩ 0
  | succ d ih =>
    by_cases he : r = []
    · subst r
      exact sorted_empty W _ _ _
    let l := r.take (2^d)
    let m := r.drop (2^d)
    have hr : l ++ m = r := List.take_append_drop _ _
    have hn := List.length_pos_of_ne_nil he
    have hl : l.length ≤ 2^d := by simp [l]
    have hm : m.length ≤ 2^d := by
      rw [pow_succ] at hd
      unfold m
      rw [List.length_drop]
      omega
    rw [←hr,List.flatten_append] at h ho
    rw [←hr,List.length_append] at hn
    have hu := ih l h.split.1 ho.split.1 (fun u hu =>
      hc u (hr ▸ List.mem_append_left m hu)) hl
    have hv := ih m h.split.2.1 ho.split.2.1 (fun u hu =>
      hc u (hr ▸ List.mem_append_right l hu)) hm
    rw [← hr,List.flatten_append,List.length_append]
    exact hu.join hv h ho hn

def positions (R : Scene α ι B Z) (l : List ι) := (occupied (R.q ∘ R.label) l).card

theorem install_sort (W : R.Witness Z') (hs : R.Stock) (h : R.Segment P l)
    (ho : R.Ordered l) :
    Sorted W P l (Nat.clog 2 (R.positions l)) (R.positions l) := by
  obtain ⟨r,hr,hn,hc⟩ := chunks (R.q ∘ R.label) ho
  have hs' := balanced W hs (Nat.clog 2 r.length) r
    (by rwa [hr]) (by rwa [hr]) hc (Nat.le_pow_clog (by decide) _)
  rw [hr,hn] at hs'
  exact hs'

end
end SFM.BaseField.Scene
