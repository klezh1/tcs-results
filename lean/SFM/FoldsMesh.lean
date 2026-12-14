module

public import SFM.FoldsGrid
public import Mathlib.Data.Nat.Log

/-!
# Short admissible subdivisions of a run

Bisect each half of the run toward its nearer end. Each portion whose
length fits in both margins can be filled using at most twice the inverse
accuracy in strips. The central cell accounts for odd run lengths.
-/

@[expose] public section

namespace SFM.Folds

open Finset Widths

noncomputable section

variable {R : Finset ℝ} {a d ε ζ l t r : ℝ} {n k : ℕ}

theorem Strips.append {S T : List (ℝ × ℝ)}
    (hS : Strips R a d ε l t S) (hT : Strips R a d ε t r T) :
    Strips R a d ε l r (S ++ T) := by
  induction hS with
  | nil => exact hT
  | cons h _ ih => exact .cons h (ih hT)

/-- Grid point number `i`, relative to the left endpoint. -/
def tick (a ζ : ℝ) (i : ℕ) : ℝ := a + (i : ℝ) * ζ

@[simp] theorem tick_zero (a ζ : ℝ) : tick a ζ 0 = a := by simp [tick]

theorem tick_increasing (a : ℝ) (hζ : 0 < ζ) : StrictMono (tick a ζ) := by
  intro i j hij
  exact add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hζ) a

private theorem tick_sub (a ζ : ℝ) {i j : ℕ} (hij : i ≤ j) :
    tick a ζ j - tick a ζ i = ((j - i : ℕ) : ℝ) * ζ := by
  rw [tick, tick, Nat.cast_sub hij]
  ring

/-- The integration grid is uniform on this run. Extra points outside the
run are unrestricted. -/
structure Mesh (R : Finset ℝ) (a ζ : ℝ) (n : ℕ) : Prop where
  pos : 0 < ζ
  points : ∀ i ≤ n, tick a ζ i ∈ R
  cells : ∀ i < n, ∀ s ∈ R, tick a ζ i < s → tick a ζ (i+1) ≤ s

/-- One way to check the cell condition is to check that every grid point
inside the run is at an integer multiple of the mesh from its left end. -/
theorem Mesh.of_points (hζ : 0 < ζ) (hm : ∀ i ≤ n, tick a ζ i ∈ R)
    (halign : ∀ s ∈ R, a < s → s ≤ tick a ζ n → ∃ j : ℕ, tick a ζ j = s) :
    Mesh R a ζ n := by
  have hinc := tick_increasing a hζ
  refine ⟨hζ, hm, ?_⟩
  intro i hi s hs his
  rcases le_total (tick a ζ n) s with h | h
  · exact (hinc.monotone hi).trans h
  · have ha : a ≤ tick a ζ i := by simpa using hinc.monotone (Nat.zero_le i)
    obtain ⟨j, rfl⟩ := halign s hs (ha.trans_lt his) h
    exact hinc.monotone (hinc.lt_iff_lt.mp his)

private theorem mesh_payment (hζ : 0 < ζ) (hε : 0 ≤ ε) (hacc : 1 ≤ ε * (k : ℝ))
    {u v : ℕ} (huv : k * u ≤ v) :
    (u : ℝ) * ζ ≤ ε * ((v : ℝ) * ζ) := by
  have hcast : (k : ℝ) * u ≤ v := by exact_mod_cast huv
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hζ.le
  calc
    _ ≤ ε * (k : ℝ) * u := le_mul_of_one_le_left (Nat.cast_nonneg _) hacc
    _ = ε * ((k : ℝ) * u) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hcast hε

private theorem mesh_strip (hm : Mesh R a ζ n) (hε : 0 ≤ ε) (hacc : 1 ≤ ε * (k : ℝ))
    {i j : ℕ} (hij : i < j) (hjn : j ≤ n)
    (hsize : j ≤ i + 1 ∨ (k * (j - i) ≤ i ∧ k * (j - i) ≤ n - j)) :
    Admissible R a (tick a ζ n) ε (tick a ζ i) (tick a ζ j) := by
  have hinc := tick_increasing a hm.pos
  refine ⟨hm.points i (hij.le.trans hjn), hm.points j hjn, ?_, hinc hij,
    hinc.monotone hjn, ?_⟩
  · simpa using hinc.monotone (Nat.zero_le i)
  · rcases hsize with h | ⟨h₁, h₂⟩
    · exact .inl fun s hs his =>
        (hinc.monotone h).trans (hm.cells i (hij.trans_le hjn) s hs his)
    · right
      rw [tick_sub a ζ hij.le, tick_sub a ζ hjn]
      have hi : tick a ζ i - a = (i : ℝ) * ζ := by simp [tick]
      rw [hi]
      exact ⟨mesh_payment hm.pos hε hacc h₁, mesh_payment hm.pos hε hacc h₂⟩

/-- Existence with a budget on the number of measurements, keeping
the original margins even when considering a subinterval. -/
private def CanTile (R : Finset ℝ) (a ζ ε : ℝ) (n i j b : ℕ) : Prop :=
  ∃ S, Strips R a (tick a ζ n) ε (tick a ζ i) (tick a ζ j) S ∧ S.length ≤ b

private theorem CanTile.join {i j u b b' b'' : ℕ}
    (h : CanTile R a ζ ε n i j b) (h' : CanTile R a ζ ε n j u b') (hs : b + b' ≤ b'') :
    CanTile R a ζ ε n i u b'' := by
  obtain ⟨S, hS, bs⟩ := h
  obtain ⟨T, hT, bt⟩ := h'
  exact ⟨S ++ T, hS.append hT, by rw [List.length_append]; omega⟩

/-- Use chunks of `q` cells, shortening only the last chunk. -/
private theorem chunks (hm : Mesh R a ζ n) (hε : 0 ≤ ε) (hacc : 1 ≤ ε * (k : ℝ))
    {i j q : ℕ} (hij : i ≤ j) (hjn : j ≤ n) (hq : 0 < q)
    (hfit : q = 1 ∨ (k * q ≤ i ∧ k * q ≤ n - j))
    (b : ℕ) (hb : j - i ≤ b * q) : CanTile R a ζ ε n i j b := by
  induction b generalizing i with
  | zero =>
    rw [Nat.zero_mul] at hb
    have heq : i = j := by omega
    subst j
    exact ⟨[], .nil _, le_rfl⟩
  | succ b ih =>
    rcases hij.eq_or_lt with rfl | hlt
    · exact ⟨[], .nil _, Nat.zero_le _⟩
    let u := min (i + q) j
    have hiu : i < u := lt_min (by omega) hlt
    have huj : u ≤ j := min_le_right _ _
    have hqu : u - i ≤ q := by unfold u; omega
    have hstrip := mesh_strip hm hε hacc hiu (huj.trans hjn) (by
      rcases hfit with heq | ⟨hl, hr⟩
      · exact .inl (by omega)
      · exact .inr ⟨(Nat.mul_le_mul_left k hqu).trans hl,
          (Nat.mul_le_mul_left k hqu).trans (hr.trans (Nat.sub_le_sub_left huj _))⟩)
    have hfit' : q = 1 ∨ k * q ≤ u ∧ k * q ≤ n - j := by omega
    have hb' : j - u ≤ b * q := by
      rw [Nat.succ_mul] at hb
      unfold u
      omega
    obtain ⟨S, hS, hlen⟩ := ih huj hfit' hb'
    exact ⟨(tick a ζ i, tick a ζ u) :: S, .cons hstrip hS, by simp [hlen]⟩

private theorem middle (hm : Mesh R a ζ n) (hk : 0 < k) (hε : 0 ≤ ε)
    (hacc : 1 ≤ ε * (k : ℝ)) {i j : ℕ} (hij : i ≤ j) (hjn : j ≤ n)
    (hl : j - i ≤ i) (hr : j - i ≤ n - j) :
    CanTile R a ζ ε n i j (2 * k) := by
  let m := j - i
  let q := max 1 (m / k)
  have hq : 0 < q := by unfold q; omega
  have hfit : q = 1 ∨ k * q ≤ i ∧ k * q ≤ n - j := by
    rcases le_total (m / k) 1 with h | h
    · exact .inl (max_eq_left h)
    · have hq' : k * q ≤ m := by rw [show q = m / k from max_eq_right h]; exact Nat.mul_div_le _ _
      exact .inr ⟨hq'.trans hl, hq'.trans hr⟩
  apply chunks hm hε hacc hij hjn hq hfit
  have hle : m / k + 1 ≤ 2 * q := by unfold q; omega
  calc
    _ ≤ k * (m / k + 1) := (Nat.lt_mul_div_succ m hk).le
    _ ≤ k * (2 * q) := Nat.mul_le_mul_left _ hle
    _ = _ := by ring

/-- On either half of the run, each bisection leaves one portion
that already fits into both margins. Recurse on the other portion. -/
private theorem tile_half (hm : Mesh R a ζ n) (hk : 0 < k) (hε : 0 ≤ ε)
    (hacc : 1 ≤ ε * (k : ℝ)) {i j : ℕ} (hij : i ≤ j) (hjn : j ≤ n)
    (hside : j - i ≤ i ∨ j - i ≤ n - j)
    (r : ℕ) (hlen : j - i ≤ 2 ^ r) :
    CanTile R a ζ ε n i j (2 * k * (r+1)) := by
  induction r generalizing i j with
  | zero =>
    rw [pow_zero] at hlen
    apply chunks hm hε hacc hij hjn (q := 1) (by decide) (.inl rfl)
    simp only [Nat.zero_add, Nat.mul_one]
    omega
  | succ r ih =>
    rw [Nat.pow_succ] at hlen
    rcases hside with hl | hr
    · let m := i + (j-i) / 2
      have him : i ≤ m := Nat.le_add_right _ _
      have hmj : m ≤ j := by unfold m; omega
      have hmid := middle hm hk hε hacc him (hmj.trans hjn)
        (by unfold m; omega) (by unfold m; omega)
      have hrec := ih hmj hjn (.inl (by unfold m; omega)) (by unfold m; omega)
      exact hmid.join hrec (by apply le_of_eq; ring)
    · let m := j - (j-i) / 2
      have him : i ≤ m := by unfold m; omega
      have hmj : m ≤ j := Nat.sub_le _ _
      have hrec := ih him (hmj.trans hjn) (.inr (by unfold m; omega)) (by unfold m; omega)
      have hmid := middle hm hk hε hacc hmj hjn (by unfold m; omega) (by unfold m; omega)
      exact hrec.join hmid (by apply le_of_eq; ring)

/-- A uniform run of `n` cells admits at most `4 k (⌈log₂ n⌉ + 1) + 1`
strips when the inverse accuracy is at most `k`. -/
theorem Mesh.subdivide (hm : Mesh R a ζ n) (hk : 0 < k) (hε : 0 ≤ ε)
    (hacc : 1 ≤ ε * (k : ℝ)) :
    ∃ S, Strips R a (tick a ζ n) ε a (tick a ζ n) S ∧
      S.length ≤ 4 * k * (Nat.clog 2 n + 1) + 1 := by
  let l := n / 2
  let u := n - l
  have hlu : l ≤ u := by unfold u l; omega
  have hun : u ≤ n := Nat.sub_le _ _
  have hpow := Nat.le_pow_clog Nat.one_lt_two n
  have hleft := tile_half hm hk hε hacc (Nat.zero_le l) (hlu.trans hun)
    (.inr (by unfold l; omega)) (Nat.clog 2 n) (by omega)
  have hright := tile_half hm hk hε hacc hun le_rfl
    (.inl (by unfold u l; omega)) (Nat.clog 2 n) (by omega)
  have hmid := chunks hm hε hacc hlu hun (q := 1) (by decide) (.inl rfl)
    1 (by unfold u l; omega)
  have hh : CanTile R a ζ ε n 0 n (4 * k * (Nat.clog 2 n + 1) + 1) :=
    (hleft.join hmid le_rfl).join hright (by apply le_of_eq; ring)
  simpa only [CanTile, tick_zero] using hh

variable {α : Type*} [Fintype α] [DecidableEq α]
  {f : Finset α → ℝ} {g q φ : α → ℝ} {c : ℝ}

/-- Existence of a short list of measured endpoint pairs, including the
mass estimate and the charge on precisely the masks being measured. -/
theorem measured_run (hf : IsSubmodular f) (he : f ∅ = 0) (hg : IsBase f g)
    (hq : lovasz f q = ∑ i, q i * g i) (hgrid : Grid R q φ)
    (hr : Run q φ a (tick a ζ n) c) (hm : Mesh R a ζ n)
    (hk : 0 < k) (hε : 0 ≤ ε) (hacc : 1 ≤ ε * (k : ℝ)) :
    ∃ S, Strips R a (tick a ζ n) ε a (tick a ζ n) S ∧
      S.length ≤ 4 * k * (Nat.clog 2 n + 1) + 1 ∧
      0 ≤ tally S (measured f q φ) ∧
      0 ≤ sweep R a (tick a ζ n) (profile f q φ) - tally S (measured f q φ) ∧
      sweep R a (tick a ζ n) (profile f q φ) - tally S (measured f q φ) ≤
        ε * tally S (charge f g q φ) ∧
      tally S (charge f g q φ) ≤ centeredWidth f q φ := by
  obtain ⟨S, hS, hsize⟩ := hm.subdivide hk hε hacc
  obtain ⟨h₀, h₁, h₂, h₃⟩ := window_estimates hf he hg hq hgrid hε (.run hr hS)
  exact ⟨S, hS, hsize, h₀, sub_nonneg.mpr h₁, h₃, h₂.trans (window_energy he hg hq hgrid _ _)⟩

end

end SFM.Folds
