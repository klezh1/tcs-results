module

public import JRP.Laws

/-!
Changing a probe by counting draws. Translate the terminal coordinate and
the coordinates of the observed gaps by the next gap. Wherever this fits,
the translation is injective because it leaves the next gap unchanged.
-/

@[expose] public section

namespace JRP
open Finset
open scoped Classical
noncomputable section

private def shift (B e : ℕ) (s : Finset ℕ) (v : Seq) : Seq :=
  fun z => if z ∈ s then v z - gap B v e else v z

/-- Compare the successful draws by an injection into the original box. -/
private theorem shift_success {m B e : ℕ} {s : Finset ℕ} {P Q : Seq → Prop}
    (he : e ∉ s)
    (hPQ : ∀ v, (∀ z ∈ s, gap B v e ≤ v z) → P v → Q (shift B e s v)) :
    (∑ v ∈ vs m B with ∀ z ∈ s, gap B v e ≤ v z, ind (P v)) ≤
      ∑ v ∈ vs m B, ind (Q v) := by
  refine sum_le_sum_of_injOn (shift B e s) ?_ ?_ ?_ (fun _ _ _ => Nat.zero_le _)
  · intro v hv w hw h
    have hgap : gap B v e = gap B w e := by
      have heq : v e = w e := by simpa only [shift, ite_eq_right he] using congrFun h e
      rw [gap, gap, heq]
    funext z
    have hz := congrFun h z
    by_cases hzs : z ∈ s
    · have hvz := (mem_filter.mp hv).2 z hzs
      have hwz := (mem_filter.mp hw).2 z hzs
      simp only [shift, ite_eq_left hzs] at hz
      omega
    · simpa only [shift, ite_eq_right hzs] using hz
  · apply image_subset_iff.mpr
    intro v hv
    obtain ⟨hlt, hzero⟩ := mem_box.mp (mem_filter.mp hv).1
    have hle (z : ℕ) : shift B e s v z ≤ v z := by
      unfold shift
      split
      · exact Nat.sub_le _ _
      · exact le_rfl
    refine mem_box.mpr ⟨fun z hz => lt_of_le_of_lt (hle z) (hlt z hz), ?_⟩
    exact fun z hz => Nat.eq_zero_of_le_zero ((hle z).trans_eq (hzero z hz))
  · intro v hv
    by_cases hp : P v
    · simp [ind, hp, hPQ v (mem_filter.mp hv).2 hp]
    · simp [ind, hp]

/-- Each translated coordinate has width at least `B^(e+1)`. -/
private theorem shift_tail {m B e z : ℕ} (hB : 2 ≤ B) (hez : e < z) (hz : z ≤ 2^m) :
    B * (∑ v ∈ vs m B, ind (v z < 2 * B^e)) ≤ 2 * (vs m B).card := by
  have hb : 0 < B := by omega
  have hw : B^(e+1) ≤ B^z := Nat.pow_le_pow_right hb hez
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hb e)
  rw [← mul_assoc, ← pow_succ]
  refine (Nat.mul_le_mul_right _ hw).trans ?_
  rw [← mul_assoc, mul_comm (B^e) 2]
  exact box_tail (n := 2^m+1) (w := fun i => B^i) (j := z) (a := 2 * B^e) (by omega)

/-- Charge every unsuccessful draw to a coordinate too small for the shift. -/
private theorem shift_bound {m B e : ℕ} {s : Finset ℕ} {P Q : Seq → Prop}
    (hB : 2 ≤ B) (he : e < 2^m) (hs : ∀ z ∈ s, e < z ∧ z ≤ 2^m)
    (hc : s.card ≤ m)
    (hPQ : ∀ v, (∀ z ∈ s, gap B v e ≤ v z) → P v → Q (shift B e s v)) :
    B * (∑ v ∈ vs m B, ind (P v)) ≤
      B * (∑ v ∈ vs m B, ind (Q v)) + 2 * m * (vs m B).card := by
  let good := fun v : Seq => ∀ z ∈ s, gap B v e ≤ v z
  have he' : e ∉ s := fun h => lt_irrefl _ (hs e h).1
  rw [← sum_filter_add_sum_filter_not (vs m B) good (fun v => ind (P v)), mul_add]
  refine Nat.add_le_add (Nat.mul_le_mul_left B (shift_success he' hPQ)) ?_
  calc
    _ ≤ B * ∑ v ∈ vs m B, ∑ z ∈ s, ind (v z < 2 * B^e) := by
      apply Nat.mul_le_mul_left
      refine le_trans ?_ (sum_le_sum_of_subset (filter_subset (fun v => ¬good v) (vs m B)))
      apply sum_le_sum
      intro v hv
      obtain ⟨hbox, hbad⟩ := mem_filter.mp hv
      have hve : v e < B^e := (mem_box.mp hbox).1 e (by omega)
      have hfail : ∃ z ∈ s, v z < gap B v e := by
        by_contra h
        exact hbad (fun z hz => le_of_not_gt (fun hlt => h ⟨z, hz, hlt⟩))
      obtain ⟨z, hz, hlt⟩ := hfail
      have hvz : v z < 2 * B^e := by
        unfold gap at hlt
        omega
      refine le_trans ?_ (single_le_sum (f := fun t => ind (v t < 2 * B^e))
        (fun _ _ => Nat.zero_le _) hz)
      unfold ind
      rw [ite_eq_left hvz]
      split <;> simp
    _ = ∑ z ∈ s, B * ∑ v ∈ vs m B, ind (v z < 2 * B^e) := by rw [sum_comm, mul_sum]
    _ ≤ ∑ _z ∈ s, 2 * (vs m B).card :=
      sum_le_sum fun z hz => shift_tail hB (hs z hz).1 (hs z hz).2
    _ = 2 * s.card * (vs m B).card := by
      rw [sum_const, Nat.nsmul_eq_mul, mul_left_comm, mul_assoc]
    _ ≤ 2 * m * (vs m B).card := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hc)

/-- Replace the next observed mark by the terminal date as probe. The
prefix through index `l` is unchanged on every successful translation. -/
theorem probe_swap {m B q j l : ℕ} {F : Rule} {u : Seq}
    (hB : 2 ≤ B) (hu : u ∈ us m) (hj : j < l) (hl : l + 1 < m) :
    B * (∑ v ∈ vs m B,
       ind (hit q (dom m B) F (marks m B u v) j l (marks m B u v (l+1)))) ≤
    B * (∑ v ∈ vs m B,
       ind (hit q (dom m B) F (marks m B u v) j l (terminal m B v))) +
    2 * m * (vs m B).card := by
  let e := expo m u (l+1)
  let s := insert (2^m) ((range (l+1)).image (expo m u))
  have he : e < 2^m := expo_lt _
  have hs : ∀ z ∈ s, e < z ∧ z ≤ 2^m := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact ⟨he, le_rfl⟩
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
      exact ⟨expo_strict hu (mem_range.mp hi) hl, (expo_lt i).le⟩
  have hc : s.card ≤ m := by
    calc
      s.card ≤ ((range (l+1)).image (expo m u)).card + 1 := card_insert_le _ _
      _ ≤ (range (l+1)).card + 1 := Nat.add_le_add_right card_image_le _
      _ ≤ m := by
        rw [card_range]
        exact hl
  refine shift_bound hB he hs hc ?_
  intro v good hhit
  have hadd (z : ℕ) (hz : z ∈ s) : gap B (shift B e s v) z + gap B v e = gap B v z := by
    change B^z + (if z ∈ s then v z - gap B v e else v z) + gap B v e = B^z + v z
    rw [ite_eq_left hz, add_assoc, Nat.sub_add_cancel (good z hz)]
  have ht : terminal m B (shift B e s v) + gap B v e = terminal m B v := by
    unfold terminal
    rw [add_right_comm, hadd _ (mem_insert_self _ _)]
  have hm (i : ℕ) (hi : i ≤ l) :
      marks m B u (shift B e s v) i = marks m B u v i := by
    have hz : expo m u i ∈ s :=
      mem_insert_of_mem (mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hi)))
    unfold marks
    rw [← ht, ← hadd _ hz, Nat.add_sub_add_right]
  have hp (k : ℕ) (hk : k ≤ l) :
      pref (marks m B u (shift B e s v)) k = pref (marks m B u v) k := by
    apply image_congr
    intro i hi
    exact hm i ((mem_range.mp hi).le.trans hk)
  have hr : terminal m B (shift B e s v) = marks m B u v (l+1) := by
    change _ = terminal m B v - gap B v e
    rw [← ht, Nat.add_sub_cancel]
  unfold hit inc scores
  rw [hp (j+1) hj, hp j hj.le, hm (l-1) (Nat.sub_le _ _), hm l le_rfl, hr]
  exact hhit

end
end JRP
