module

public import SFM.BaseFieldTieChoice
public import SFM.BaseFieldTree

/-!
# A prescribed balanced sequence of canonical local comparisons

The split depends on the occupied positions alone. Each nonempty leaf
uses the fixed tie comparison and each internal node uses the fixed
merge comparison. This makes the lists available for selective reuse.
-/

@[expose] public section
namespace SFM.BaseField.Scene
open Finset Interleave PriceTransport Slots Runs
open scoped Classical
noncomputable section

variable {α ι B Z Z' : Type} [DecidableEq α] [Fintype B] [DecidableEq B] [Fintype Z]
    [Fintype Z'] {R : Scene α ι B Z} {P : Finset α} {l m : List ι}
    {W : R.Witness Z'} {d i j : ℕ}

def sortAt (W : R.Witness Z') (P : Finset α) : ℕ → List (List ι) → List (Instruction α ι)
  | 0, [] => []
  | 0, u::_ => tieAt W P u
  | d+1, r =>
    if r = [] then [] else
    let u := r.take (2^d)
    let v := r.drop (2^d)
    sortAt W P d u ++ sortAt W (P ∪ cover R.atom u.flatten) d v ++
      R.mergeAt P u.flatten v.flatten

variable [Nonempty Z] [Nonempty Z']

omit [Nonempty Z] in
theorem sortedAt_empty (W : R.Witness Z') (P : Finset α) (d k : ℕ) :
    SortedAt W P [] d k [] := by
  have h : R.sorted [] = [] := (List.Perm.nil_eq (R.sorted_perm [])).symm
  refine ⟨.empty,by rw [h]; exact .idle,Nat.zero_le _,?_⟩
  intro f hf
  have hs : R.Segment P [] := ⟨.nil,by simp [cover],Nat.zero_le _,by simp⟩
  rw [h]
  refine ⟨by simp [Drop],?_⟩
  simp only [bill,List.map_nil,List.sum_nil]
  exact add_nonneg (mul_nonneg (tieCoefficient_nn W) (hs.J_nn W hf .nil))
    (mul_nonneg (R.costAt_nn d) (hs.residual_nn hf))

private theorem arithmeticAt {A B C x y z x' y' z' w : ℝ} (ha : 0 ≤ A)
    (hb : 0 ≤ B) (hc : 0 ≤ C) (hx : x + x' ≤ z) (hy : y + y' ≤ w)
    (hz : z' ≤ w) :
    A * x + B * y + (A * x' + B * y') + C * z' ≤ A * z + (B+C) * w := by
  linarith only [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb,
    mul_le_mul_of_nonneg_left hz hc]

theorem SortedAt.join {a b : List (Instruction α ι)}
    (hl : SortedAt W P l d i a) (hr : SortedAt W (P ∪ cover R.atom l) m d j b)
    (hs : R.Segment P (l ++ m)) (ho : R.Ordered (l ++ m)) (hk : 0 < i + j) :
    SortedAt W P (l ++ m) (d+1) (i+j) (a ++ b ++ R.mergeAt P l m) := by
  obtain ⟨ha,hla,hia,hca⟩ := hl
  obtain ⟨hb,hlb,hib,hcb⟩ := hr
  obtain ⟨hc,hlc,hic,hcc⟩ := mergeAt_valid hs ho
  refine ⟨(ha.append hb).append hc,(hla.append hlb).join hlc,?_,?_⟩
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
  exact arithmeticAt (tieCoefficient_nn W) (R.costAt_nn d)
    (mul_nonneg (Nat.cast_nonneg _) R.coefficient_nn)
    (hs.J_append W hf ho) (hs.append_bound hf) hd.decreases

theorem sortAt_valid (W : R.Witness Z') (hs : R.Stock) (d : ℕ) (r : List (List ι))
    (h : R.Segment P r.flatten) (ho : R.Ordered r.flatten)
    (hc : ∀ u ∈ r, constant (R.q ∘ R.label) u)
    (hd : r.length ≤ 2^d) : SortedAt W P r.flatten d r.length (sortAt W P d r) := by
  induction d generalizing P r with
  | zero =>
    cases r with
    | nil => exact sortedAt_empty W _ _ _
    | cons u r =>
      have he : r = [] := by simpa using hd
      subst r
      simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at h ho ⊢
      have hu := hc u List.mem_cons_self
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hu.1
      exact tieAt_valid W h hs hu.1 ⟨_,fun i hi => hu.2 i hi x hx⟩
  | succ d ih =>
    by_cases he : r = []
    · subst r
      simp only [sortAt,List.flatten_nil,List.length_nil]
      exact sortedAt_empty W _ _ _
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
    rw [sortAt,ite_eq_right he]
    change SortedAt W P r.flatten (d+1) r.length _
    have ef : r.flatten = l.flatten ++ m.flatten := by rw [← List.flatten_append,hr]
    have el : r.length = l.length + m.length := by rw [← List.length_append,hr]
    rw [ef,el]
    exact hu.join hv h ho hn

end
end SFM.BaseField.Scene
