module

public import SFM.BaseFieldFactory
public import SFM.BaseFieldCrossing
import Mathlib.Tactic.Positivity

/-!
# Installing a stable merge without simultaneous rounds

Each strict inversion pays at most a constant times the starting
weighted residual of the entire merge. This spends a quadratic factor
in the number of keys on the transport bill, but preserves the sharper
score-loss estimate by telescoping actual gains. It also keeps a direct
serial list of the comparisons paid at their own prefixes.
-/

@[expose] public section
namespace SFM.BaseField.Scene
open Finset Interleave PriceTransport Slots
noncomputable section

variable {α ι B Z : Type} [DecidableEq α] [Fintype B] [DecidableEq B] [Fintype Z]
    [Nonempty Z] {R : Scene α ι B Z} {P : Finset α} {u v : List ι} {m : ℕ}

def Merge (R : Scene α ι B Z) (P : Finset α) (m : ℕ) (u v : List ι) :=
  ∃ acts : List (Instruction α ι), R.Ready acts ∧ Ledger R.atom P u v acts ∧
    acts.length ≤ m ∧ ∀ f, IsSubmodular f →
      R.residual f P v ≤ R.residual f P u ∧
      |R.score f P v - R.score f P u| ≤ 2 * (R.residual f P u - R.residual f P v) ∧
      bill R.atom f acts ≤ (m : ℝ) * R.coefficient * R.residual f P u

omit [Nonempty Z] in
theorem Merge.join {w : List ι} {n : ℕ} (h : R.Merge P m u v) (k : R.Merge P n v w) :
    R.Merge P (m+n) u w := by
  obtain ⟨a,ha,hl,hm,hc⟩ := h
  obtain ⟨b,hb,hr,hn,hd⟩ := k
  refine ⟨a ++ b,ha.append hb,hl.join hr,by rw [List.length_append]; omega,?_⟩
  intro f hf
  obtain ⟨hy,hq,hu⟩ := hc f hf
  obtain ⟨hz,hr,hv⟩ := hd f hf
  refine ⟨hz.trans hy,?_,?_⟩
  · refine (abs_sub_le _ (R.score f P v) _).trans ?_
    linarith only [hr,hq]
  · rw [bill_append,Nat.cast_add,add_mul,add_mul]
    exact add_le_add hu (hv.trans (mul_le_mul_of_nonneg_left hy
      (mul_nonneg (Nat.cast_nonneg _) R.coefficient_nn)))

set_option maxHeartbeats 800000 in
theorem move {pre post L U : List ι} {i j : ι}
    (hi : i ∈ L) (_hj : j ∈ U)
    (hl : ∀ x ∈ L, R.key x = R.key i) (hr : ∀ y ∈ U, R.key y = R.key j)
    (ho : ∀ x ∈ L, ∀ y ∈ U, R.q (R.label y) ≤ R.q (R.label x))
    (hk : R.key i < R.key j) (h : R.Segment P (pre ++ (L ++ U) ++ post)) :
    R.Merge P 1 (pre ++ (L ++ U) ++ post) (pre ++ (U ++ L) ++ post) := by
  have hn : L ++ U ≠ [] := List.ne_nil_of_mem (List.mem_append_left _ hi)
  have hm := h.middle
  have hd := (List.nodup_append.mp hm.nodup).2.2
  obtain ⟨X,_,_,_,⟨T⟩⟩ := RunTiles.exists_tiles R.label
    (signature R.N R.b R.u R.q R.z) (List.disjoint_iff_ne.mpr hd) hn
  obtain ⟨I,hp,hi,hj,hw,_,_,hc⟩ := install hm hn T T.within_swap
  have hl' : Ledger R.atom (P ∪ cover R.atom pre) (L ++ U) (U ++ L) [I] := by
    rw [← hi,← hj]
    exact Ledger.one I hp
  refine ⟨[I],hw,hl'.extend pre post,le_rfl,?_⟩
  intro f hf
  have he : ∀ x ∈ L, sameKey R.N R.b R.u R.q R.z R.F R.G (R.label x) (R.label i) :=
    fun x hx => key_eq.mp (hl x hx)
  have he' : ∀ x ∈ U, sameKey R.N R.b R.u R.q R.z R.F R.G (R.label x) (R.label j) :=
    fun x hx => key_eq.mp (hr x hx)
  have hk' : invertedPair R.N R.b R.u R.q R.z R.F R.G (R.label i) (R.label j) :=
    key_lt.mp hk
  have hs := R.tracks.merge_charge R.atom R.label R.pitch R.span hf P pre post
    hm.split.2.2 he he' ho hk'
  refine ⟨hs.1,hs.2.2.2,?_⟩
  have hm' := T.padded_metric R.metric R.effective.le
  have hb := T.merge_diameter R.atom R.tracks R.pitch R.span hf P R.disjoint
    R.one R.separates hm'.nonneg hm'.self
    (fun x y _ => by rw [mul_assoc]; exact T.padded_le R.metric R.effective.le x y)
    pre post h.nodup he he' ho hk'
  simp only [bill,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    Nat.cast_one,one_mul]
  refine (hc f).trans ((mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_)
  unfold coefficient residual
  exact le_of_eq (by ring)

theorem schedule (h : Runs.Schedule R.key (R.q ∘ R.label) m u v)
    (hs : R.Segment P u) : R.Merge P m u v := by
  induction h with
  | idle m u =>
    refine ⟨[],.empty,.idle,Nat.zero_le _,?_⟩
    intro f hf
    refine ⟨le_rfl,by simp,?_⟩
    simp only [bill,List.map_nil,List.sum_nil]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) R.coefficient_nn) (hs.residual_nn hf)
  | move pre post hi hj hl hr ho hk => exact move hi hj hl hr ho hk hs
  | join h _ ih ik => exact (ih hs).join (ik (hs.perm h.perm))

theorem merge (hs : R.Segment P (u ++ v))
    (ho : ∀ i ∈ u, ∀ j ∈ v, R.q (R.label j) ≤ R.q (R.label i)) :
    R.Merge P (R.keys.length ^ 2) (R.sorted u ++ R.sorted v) (R.sorted (u ++ v)) :=
  schedule (Runs.Schedule.merge R.key keys_ordered ho)
    (hs.perm ((R.sorted_perm u).append (R.sorted_perm v)))

end
end SFM.BaseField.Scene
