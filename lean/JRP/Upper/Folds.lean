module

public import JRP.Upper.Ancestor
public import JRP.Upper.Short
public import JRP.Upper.DepthPrice
public import JRP.Upper.HardPrice
public import JRP.Upper.Release

/-!
Two calendar reductions. The first turns arbitrary windows into
release dates. The second separates a short calendar from the ancestor
menus. Depth calendars may be padded with copies of the leaf depth,
with zero additional fractional mass. The median paths, retained row
classes and recovered dates are shared across the entire price family.
-/

@[expose] public section
namespace JRP.Upper
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {σ : Type*} {w h K U : ℕ} {A : Finset ι} {lo hi m : ι → ℕ}
    {x : Table ι} {g : σ → Series ι}

/-- Use the least fitting height at each fold, even for a loose bound on `w`. -/
def padHeight (n : ℕ) : ℕ :=
  Nat.find (p := fun d => n ≤ 2^d) ⟨n, Nat.lt_two_pow_self.le⟩

theorem padHeight_spec (n : ℕ) : n ≤ 2^padHeight n := by
  unfold padHeight
  exact Nat.find_spec (p := fun d => n ≤ 2^d) _

theorem padHeight_le {n d : ℕ} (hn : n ≤ 2^d) : padHeight n ≤ d := by
  unfold padHeight
  exact Nat.find_min' _ hn

theorem padHeight_size {n : ℕ} (hn : 0 < n) : 2^padHeight n < 2*n := by
  cases he : padHeight n with
  | zero => omega
  | succ d =>
    have hlt : 2^d < n := lt_of_not_ge fun hle => by
      have := padHeight_le hle
      omega
    rw [Nat.pow_succ']
    omega

private theorem all_paths (hK : 0 < K) (hx : ∀ i ∈ A, total (2^h) x i = K) :
    ∃ m : ι → ℕ, (∀ i, m i < 2^h) ∧ ∀ i ∈ A, OnPath h K x m i := by
  obtain ⟨z, hz⟩ := choose_paths hK hx
  let p (i : ι) := if i ∈ A then z i else 0
  refine ⟨p, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ A
    · simpa [p, hi] using (hz i hi).1
    · simp [p, hi]
  · intro i hi
    simpa [OnPath, p, hi] using hz i hi

theorem depth_total (hU : h+1 ≤ U) {i : ι} (hp : OnPath h K x m i)
    (hx : total (2^h) x i = K) : total U (depthX h K x m) i = K := by
  calc
    _ = total (h+1) (depthX h K x m) i := by
      symm
      apply sum_subset (range_mono hU)
      intro d _ hd
      have hdh : ¬d ≤ h := fun he => hd (mem_range.mpr (Nat.lt_succ_of_le he))
      simp [depthX, hdh]
    _ = total (h+1) (traced h K x m) i := by
      unfold total mass
      apply sum_congr rfl
      intro d hd
      simp [depthX, Nat.lt_succ_iff.mp (mem_range.mp hd)]
    _ = K := trace_total hp hx

private theorem pos_times {k t : ℕ} {i : ι} (hp : 0 < times k x t i) : 0 < x t i :=
  Nat.pos_of_ne_zero fun e => by simp [times, scale, e] at hp

variable [Fintype ι] [DecidableEq ι]

/-- The part assigned to left endpoints is rounded on a short calendar. -/
private theorem via_light {u : ℕ} (hg : ∀ p, Chrono (g p)) (hK : 0 < K)
    (hu : h+1 ≤ 2^u) (huw : u ≤ w+2)
    (hm : ∀ i, m i < 2^h) (hp : ∀ i ∈ A, OnPath h K x m i)
    (hs : ∀ i ∈ A, ∀ t < 2^h, 0 < x t i → lo i ≤ t)
    (hbig : ∀ i ∈ A, K ≤ 2 * total (2^u) (lightX h K x m) i) :
    Serves (2^h) K g A (fun i t => lo i ≤ t) (fun p => 8*(w+4) * frac (2^h) (g p) x) := by
  let y := lightX h K x m
  let G (p : σ) := grouped h (g p) m (fun _ => false)
  have hG (p : σ) : Chrono (G p) := grouped_chrono (hg p) (.inl fun _ => rfl)
  obtain ⟨b, hb⟩ := light_release hp hs
  let k := (w+4)*2
  have hx (i : ι) (hi : i ∈ A) : (u+2)*K ≤ total (2^u) (times k y) i := by
    rw [total_times, show k = (w+4)*2 from rfl, Nat.mul_assoc]
    refine (Nat.mul_le_mul_right K (by omega : u+2 ≤ w+4)).trans ?_
    exact Nat.mul_le_mul_left _ (hbig i hi)
  have hsup (i : ι) (hi : i ∈ A) (t : ℕ) (ht : t < 2^u) (he : 0 < times k y t i) :
      b i ≤ t ∧ t ≤ 2^u := ⟨(hb i hi).1 t (pos_times he), ht.le⟩
  obtain ⟨z, hz, hprice⟩ := short_round (hi := fun _ => 2^u) hG hK hx hsup
  refine ⟨fun i => recover h m (fun _ => false) (z i) i,
    fun i hi => (hb i hi).2 _ (hz i hi).2.1, ?_⟩
  intro p
  have hl := grouped_lift (h := h) (T := 2^h) (m := m) (side := fun _ => false) (hg p)
    (fun i hi => (hz i hi).1)
  refine le_trans (Nat.mul_le_mul_left K hl) (le_trans (hprice p) ?_)
  rw [frac_times (hG p)]
  apply le_trans (Nat.mul_le_mul_left _ (light_price (hg p) hu K x m hm))
  unfold k
  exact le_of_eq (by ring)

/-- The remaining part uses right endpoints on the ancestor chain of its median. -/
private theorem via_hard (hg : ∀ p, Chrono (g p)) (hK : 0 < K)
    (hw : h ≤ 2^(w+1)) (hp : ∀ i ∈ A, OnPath h K x m i) (hm : ∀ i, m i < 2^h)
    (hs : ∀ i ∈ A, ∀ t < 2^h, 0 < x t i → lo i ≤ t)
    (hbig : ∀ i ∈ A, K ≤ 2 * total (2^h) (hardX h K x m) i) :
    Serves (2^h) K g A (fun i t => lo i ≤ t)
      (fun p => 4*(2+2*(w+1)) * frac (2^h) (g p) x) := by
  let y := hardX h K x m
  let k := (2+2*(w+1))*2
  have hx (i : ι) (hi : i ∈ A) :
      (2+2*(w+1))*K ≤ total (2^h) (times k y) i := by
    rw [total_times, show k = (2+2*(w+1))*2 from rfl, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (hbig i hi)
  have hsup (i : ι) (_hi : i ∈ A) (t : ℕ) (ht : t < 2^h) (he : 0 < times k y t i) :
      Anc h (m i) t := hard_legal ht (pos_times he)
  obtain ⟨z, hz, hprice⟩ := ancestor_round hg hK hw (fun i _ => hm i) hsup hx
  refine ⟨z, ?_, ?_⟩
  · intro i hi
    exact ⟨(hz i hi).1, (hs i hi _ (hm i) (hp i hi).2.1).trans (anc_ge (hz i hi).2)⟩
  · intro p
    apply le_trans (hprice p)
    dsimp only
    rw [frac_times (hg p)]
    apply le_trans (Nat.mul_le_mul_left _ (hard_price (hg p) h K x m hm))
    unfold k
    exact le_of_eq (by ring)

theorem release_round (hg : ∀ p, Chrono (g p)) (hK : 0 < K) (hw : h ≤ 2^(w+1))
    (hx : ∀ i ∈ A, total (2^h) x i = K)
    (hs : ∀ i ∈ A, ∀ t < 2^h, 0 < x t i → lo i ≤ t) :
    Serves (2^h) K g A (fun i t => lo i ≤ t)
      (fun p => 16*(w+3) * frac (2^h) (g p) x) := by
  obtain ⟨m, hm, hp⟩ := all_paths hK hx
  have hw' : h+1 ≤ 2^(w+2) := by
    rw [Nat.pow_succ]
    have := Nat.two_pow_pos (w+1)
    omega
  let u := padHeight (h+1)
  have hu : h+1 ≤ 2^u := padHeight_spec _
  have huw : u ≤ w+2 := padHeight_le hw'
  let B := A.filter (fun i => K ≤ 2 * total (2^u) (lightX h K x m) i)
  let C := A.filter (fun i => K ≤ 2 * total (2^h) (hardX h K x m) i)
  have hc (i : ι) (hi : i ∈ A) : i ∈ B ∨ i ∈ C := by
    have he := split_total hu (hp i hi) (hx i hi)
    simp only [B, C, mem_filter, hi, true_and]
    omega
  have hB := via_light (A := B) hg hK hu huw hm
    (fun i hi => hp i (mem_filter.mp hi).1)
    (fun i hi => hs i (mem_filter.mp hi).1) (fun i hi => (mem_filter.mp hi).2)
  have hC := via_hard (A := C) hg hK hw
    (fun i hi => hp i (mem_filter.mp hi).1) hm
    (fun i hi => hs i (mem_filter.mp hi).1) (fun i hi => (mem_filter.mp hi).2)
  exact (serves_union hg hB hC hc).more (fun p => le_of_eq (by ring))

/-- The two reductions give one assignment for every price in the family. -/
theorem dyadic_round {f : σ → Rate ι} (hf : ∀ p, OK (f p)) (hK : 0 < K) (hw : h ≤ 2^(2^w))
    (hx : ∀ i ∈ A, total (2^h) x i = K)
    (hs : ∀ i ∈ A, ∀ t < 2^h, 0 < x t i → lo i ≤ t ∧ t ≤ hi i) :
    Serves (2^h) K (fun p _ => f p) A (fun i t => lo i ≤ t ∧ t ≤ hi i)
      (fun p => 128*(w+3) * frac (2^h) (fun _ => f p) x) := by
  obtain ⟨m, hm, hp⟩ := all_paths hK hx
  obtain ⟨side, b, hb⟩ := full_release hp hs
  let G (p : σ) := grouped h (fun _ => f p) m side
  let H := padHeight (h+1)
  have hG (p : σ) : Chrono (G p) :=
    grouped_chrono (chrono_const (hf p)) (.inr fun _ _ => rfl)
  have hU : h+1 ≤ 2^H := padHeight_spec _
  have hH : H ≤ 2^(w+1) := by
    have hfit : H ≤ 2^w+1 := by
      apply padHeight_le
      rw [Nat.pow_succ]
      have := Nat.two_pow_pos (2^w)
      omega
    rw [Nat.pow_succ]
    have := Nat.two_pow_pos w
    omega
  have ht (i : ι) (ha : i ∈ A) := depth_total hU (hp i ha) (hx i ha)
  obtain ⟨z, hz, hprice⟩ := release_round (lo := b) hG hK hH ht
    (fun i ha t _ => (hb i ha).1 t)
  refine ⟨fun i => recover h m side (z i) i, fun i ha => (hb i ha).2 _ (hz i ha).2, ?_⟩
  intro p
  have hl := grouped_lift (h := h) (T := 2^h) (m := m) (side := side) (chrono_const (hf p))
    (fun i ha => (hz i ha).1)
  apply le_trans (Nat.mul_le_mul_left K hl)
  apply le_trans (hprice p)
  apply le_trans (Nat.mul_le_mul_left _ (depth_price (hf p) hU K x m side hm))
  exact le_of_eq (by ring)

end
end JRP.Upper
