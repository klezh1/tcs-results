module

public import SFM.FrozenBankDirty

/-!
# Counting lattice sites near the moved coordinates

A reset only changes the labels near its exposed coordinates. There
are few lattice sites in each such neighborhood, regardless of how
many physical elements the current partition assigns to a single tie.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Projection
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch
open BaseField BaseField.Windows FilterMesh
open scoped Classical
noncomputable section

variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Budget.Scale} {n m : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T : E.Row}
    {Z : Finset (Index m)} (W : E.Watch R T Z)

private theorem band_size (d : ℕ) (hd : s.p (-32000384) ≤ Repair.Dyadic.unit d)
    (I : Finset ℕ) (x : ℝ)
    (h : ∀ i ∈ I, |(i:ℝ)*Repair.Dyadic.unit d - x| ≤ s.p (-15871000)) :
    (I.card:ℝ) ≤ s.p 16130000 := by
  rcases I.eq_empty_or_nonempty with h₀|h₀
  · rw [h₀,card_empty,Nat.cast_zero]
    exact s.nn _
  let i := I.min' h₀
  let j := I.max' h₀
  have hi : i ∈ I := min'_mem _ _
  have hj : j ∈ I := max'_mem _ _
  have hij : i ≤ j := le_max' _ _ hi
  have hsub : I ⊆ Icc i j := fun l hl => mem_Icc.mpr ⟨min'_le _ _ hl,le_max' _ _ hl⟩
  have ht := Nat.cast_le (α := ℝ) |>.mpr (card_le_card hsub)
  rw [Nat.card_Icc,Nat.cast_sub (hij.trans (Nat.le_succ _)),Nat.cast_succ] at ht
  have hh : (j:ℝ) - i ≤ 2 * s.p 16129384 := by
    apply le_of_mul_le_mul_right _ (s.positive (-32000384))
    refine (mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr (Nat.cast_le.mpr hij))).trans ?_
    rw [mul_assoc,s.mul]
    change _ ≤ 2*s.p (-15871000)
    linarith only [(abs_le.mp (h i hi)).1,(abs_le.mp (h j hj)).2]
  linarith only [ht,hh,s.step_le (show (16129384:ℤ) < 16130000 by decide),
    s.pzero,s.mono (show (0:ℤ) ≤ 16129384 by decide)]

def band (x : Fin m) :=
  (univ.image W.position).filter fun i : ℕ =>
    |(i:ℝ)*Repair.Dyadic.unit (mesh s) - E.first.p (.inr x)| ≤ s.p (-15871000)

def traceSites :=
  (W.moved.biUnion (band W)).image fun i : ℕ => (i:ℝ)*Repair.Dyadic.unit (mesh s)

theorem trace_count (hz : (Z.card:ℝ) ≤ s.p 2240000) :
    ((traceSites W).card : ℝ) ≤ s.p 19074000 := by
  have ht : ∀ x, ((band W x).card:ℝ) ≤ s.p 16130000 :=
    fun x => band_size (mesh s) (Repair.Dyadic.choose s).choose_spec.lower
      _ (E.first.p (.inr x)) fun _ hi => (mem_filter.mp hi).2
  have hb : (traceSites W).card ≤ ∑ x ∈ W.moved, (band W x).card :=
    card_image_le.trans card_biUnion_le
  refine (Nat.cast_le.mpr hb).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum fun x _ => ht x).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (W.moved_bound hz) (s.nn _)).trans_eq (s.mul _ _)

variable {W} {g : Ground m} (J : Projection W g)
    (w : Window (Index m) (mesh s))

theorem trace_cover (hc : s.p 2240064 ≤ (Fintype.card (Index m):ℝ))
    (hw : dirty J w) (hu : width w.1 ≤ 4*s.p (-15871935))
    {y : ℝ} (hy : y ∈ univ.image J.active.layout.q)
    (hin : inside (width w.1) w.2 y) :
    y ∈ traceSites W := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  have hq := live_q J i
  have he : (W.position (J.delegate i):ℝ) * Repair.Dyadic.unit (mesh s) = J.active.layout.q i :=
    W.physical (J.delegate i)
  have hl := hin.1.trans hq.2.le
  have hr := hq.1.trans hin.2
  have hab := hin.1.trans hin.2.le
  unfold dirty at hw
  dsimp only at hw
  obtain ⟨x,hx,ha,hb⟩ := (hw.resolve_left hc.not_gt).resolve_left (not_not.mpr ⟨hl,hr,hab⟩)
  apply mem_image.mpr
  refine ⟨W.position (J.delegate i),mem_biUnion.mpr ⟨x,hx,
    mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),?_⟩⟩,he⟩
  rw [he]
  have hd : hi (width w.1) w.2 - lo (width w.1) w.2 = width w.1 := by unfold hi lo; ring
  rw [abs_le]
  constructor <;> linarith only [ha,hb,hu,hin.1,hin.2,hd,
    s.step_le (show (-15871935:ℤ) < -15871000 by decide),
    s.mono (show (-31360000:ℤ) ≤ -15871935 by decide),s.nn (-15871935)]

end
end SFM.LiveProgress.Reset.Projection

