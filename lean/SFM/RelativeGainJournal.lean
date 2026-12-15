module
public import SFM.RelativeGainSupport

/-!
# Decoding the graph and the decreasing flag at a reached launch

Each signed edge is read at its original slot, which is known on the
launch fiber. Connectedness of the registered graph decodes every eligible
pair. Flag slots encode erasures since the public epoch start. The bounds
apply to a candidate transcript on the launch law, as well as to an actual
continuation stopped at a later observation.
-/

@[expose] public section
namespace SFM.RelativeGain
open Finset Resample Movement Ticks Information
open scoped Classical
noncomputable section

variable {Ω T L U : Type*} [Fintype Ω] {H : History Ω T}
  {X : L → Ω → Bool} {N : ℕ} {d₀ : ℝ}

theorem positive_view (u : Stop H) {a x : Ω} (h : 0 < kernel H.μ u.view a x) :
    u.view x = u.view a := by
  by_contra he
  simp [kernel, he] at h

theorem at_slot (J : Journal H X N d₀) (u : Stop H) {a x : Ω}
    (hx : 0 < kernel H.μ u.view a x) {t : ℕ} (ht : t < u.time a) :
    J.edge t x = J.edge t a :=
  J.known t x a (H.earlier ht (u.view_sound (positive_view u hx)))

theorem edge_slot (J : Journal H X N d₀) (a : Ω) {i j : L} {t : ℕ}
    (he : (i,j) ∈ J.edges a t) : ∃ k, k < t ∧ J.edge k a = some (i,j) := by
  induction t with
  | zero => simp [Journal.edges] at he
  | succ t ih =>
    rw [Journal.edges, List.mem_append] at he
    rcases he with hn | ho
    · refine ⟨t, Nat.lt_succ_self t, ?_⟩
      cases ht : J.edge t a <;> simp [ht] at hn
      exact congrArg some hn.symm
    · obtain ⟨k,hk,he⟩ := ih ho
      exact ⟨k, hk.trans (Nat.lt_succ_self t), he⟩

def bitValue (x : Bool) : ℝ := if x then 1 else 0

private theorem symbol_difference (x y w z : Bool)
    (h : (if x ≠ y then some x else none) = (if w ≠ z then some w else none)) :
    bitValue x - bitValue y = bitValue w - bitValue z := by
  cases x <;> cases y <;> cases w <;> cases z <;> simp_all [bitValue]

private theorem read_orientation (x y w z o : Bool)
    (h : bitValue x - bitValue y = bitValue w - bitValue z) :
    (x = o ∧ y = !o) ↔ (w = o ∧ z = !o) := by
  cases x <;> cases y <;> cases w <;> cases z <;> cases o <;>
    norm_num [bitValue] at h <;> simp

theorem edge_difference (J : Journal H X N d₀) (u : Stop H) {a x y : Ω}
    (hc : u.time a ≤ N) (hx : 0 < kernel H.μ u.view a x)
    (hy : 0 < kernel H.μ u.view a y)
    (hw : J.logbook (u.time a) x = J.logbook (u.time a) y)
    {i j : L} (he : (i,j) ∈ J.edges a (u.time a)) :
    bitValue (X i x) - bitValue (X j x) = bitValue (X i y) - bitValue (X j y) := by
  obtain ⟨k, hk, he⟩ := edge_slot J a he
  have h := congrFun hw ⟨k, hk.trans_le hc⟩
  simp only [Journal.logbook, word, ite_eq_left hk, Journal.symbol,
    at_slot J u hx hk, at_slot J u hy hk, he] at h
  exact symbol_difference _ _ _ _ h

theorem reads_erasure (J : Journal H X N d₀) (u : Stop H) {a x y : Ω}
    (hc : u.time a ≤ N) (hx : 0 < kernel H.μ u.view a x)
    (hy : 0 < kernel H.μ u.view a y)
    (hw : J.logbook (u.time a) x = J.logbook (u.time a) y)
    {k : ℕ} (hk : k < u.time a) : J.erased k x ↔ J.erased k y := by
  have h := congrFun hw ⟨k, hk.trans_le hc⟩
  have hm := (at_slot J u hx hk).trans (at_slot J u hy hk).symm
  simp only [Journal.logbook, word, ite_eq_left hk, Journal.symbol, hm] at h
  constructor
  · intro hg
    have he := hm.symm.trans (J.separate k x hg)
    by_contra hn
    simp [he, hg, hn] at h
  · intro hg
    have he := J.separate k y hg
    by_contra hn
    simp [he, hg, hn] at h

variable (d : U → ℝ) (J : ∀ l, Journal H X N (d l)) (hd : ∀ l, 0 < d l)

/-- The event G starts true at slot t₀. On the current fiber its complement
is the occurrence of an erasure since then at each augmented scale. -/
def Erasures (u : Stop H) (a : Ω) (r : ℝ) (G : Ω → Prop) : Prop :=
  ∃ t₀ : ℕ, ∀ l, r ≤ d l → ∀ x, 0 < kernel H.μ u.view a x →
    (G x ↔ ∀ k, t₀ ≤ k → k < u.time a → ¬ (J l).erased k x)

theorem reads_flag (u : Stop H) {a : Ω} (ha : 0 < H.μ.p a)
    (hc : u.time a ≤ N) {r : ℝ} {G : Ω → Prop}
    (hg : Erasures d J u a r G) (l : U) (hl : r ≤ d l) :
    Reads (startLaw u ha) ((Journal.startRecords d J hd u).record l) G := by
  obtain ⟨t₀, he⟩ := hg
  intro x y hx hy hw
  rw [Journal.startRecords_at d J hd u l hx, Journal.startRecords_at d J hd u l hy] at hw
  rw [he l hl _ hx, he l hl _ hy]
  exact forall_congr' fun k => forall_congr' fun _ => forall_congr' fun hk =>
    not_congr (reads_erasure (J l) u hc hx hy hw hk)

variable [Fintype L] [DecidableEq L]

/-- Graph completion uses the ordinary law, even at a conditional test. -/
def Registered (u : Stop H) (a : Ω) : Prop :=
  ∀ l, Crossing.Covers univ
    (fun i j => prob (kernel H.μ u.view a) (fun x => X i x ≠ X j x) ≤ d l)
    ((J l).edges a (u.time a))

theorem reads_orientation (u : Stop H) {a : Ω} (ha : 0 < H.μ.p a)
    (hc : u.time a ≤ N) (hgraph : Registered d J u a)
    (i j : L) (l : U) (hl : prob (kernel H.μ u.view a) (fun x => X i x ≠ X j x) ≤ d l)
    (G : Ω → Prop) (hg : Reads (startLaw u ha) ((Journal.startRecords d J hd u).record l) G)
    (o : Bool) :
    Reads (startLaw u ha) ((Journal.startRecords d J hd u).record l)
      (oriented G (X i) (X j) o) := by
  intro x y hx hy hw
  have he := hg x y hx hy hw
  rw [Journal.startRecords_at d J hd u l hx, Journal.startRecords_at d J hd u l hy] at hw
  have h := (hgraph l).determines (mem_univ i) (mem_univ j) hl
    (fun k => bitValue (X k x)) (fun k => bitValue (X k y))
    (fun _ _ hkl => edge_difference (J l) u hc hx hy hw hkl)
  exact and_congr he (read_orientation _ _ _ _ _ h)

theorem ordinary_cover {n : ℝ} (u : Stop H) {a : Ω} (ha : 0 < H.μ.p a)
    (hc : u.time a ≤ N) (hgraph : Registered d J u a)
    (hs : ∀ x : ℝ, 1 / n^3 ≤ x → x ≤ 2 → ∃ l, x ≤ d l ∧ d l ≤ 2 * x)
    (i j : L) (hf : 1 / n^3 ≤ prob (kernel H.μ u.view a) (fun x => X i x ≠ X j x)) :
    LocalCover (startLaw u ha) (Journal.startRecords d J hd u)
      (fun _ => True) (X i) (X j) 2 := by
  intro _
  obtain ⟨l, hx, hx'⟩ := hs _ hf
    ((prob_le_one (kernel_nonneg _ _ _) (kernel_total _ _ ha) _).trans (by norm_num))
  refine ⟨l, ?_, reads_orientation d J hd u ha hc hgraph i j l hx _ (by simp [Reads])⟩
  rw [gap_eq]
  simpa only [Journal.startRecords, startLaw, true_and, mul_comm] using hx'

theorem conditional_cover {n r γ C : ℝ} (u : Stop H) {a : Ω} (ha : 0 < H.μ.p a)
    (hc : u.time a ≤ N) (hgraph : Registered d J u a)
    (hs : ∀ x : ℝ, 1 / n^3 ≤ x → x ≤ 2 → ∃ l, x ≤ d l ∧ d l ≤ 2 * x)
    (hr₀ : 1 / n^3 ≤ r) (hr₁ : r ≤ 2) (G : Ω → Prop) (hg : Erasures d J u a r G)
    (hr : 1 - prob (kernel H.μ u.view a) G ≤ r) (hC : 2 ≤ C)
    (hγ : 2 * (γ + r) ≤ γ * C) (i j : L)
    (hf : 0 < gap G (X i) (X j) (kernel H.μ u.view a) →
      γ ≤ gap G (X i) (X j) (kernel H.μ u.view a)) :
    LocalCover (startLaw u ha) (Journal.startRecords d J hd u) G (X i) (X j) C := by
  intro hp
  let g := gap G (X i) (X j) (kernel H.μ u.view a)
  let m := prob (kernel H.μ u.view a) (fun x => X i x ≠ X j x)
  have hm : m ≤ 1 := prob_le_one (kernel_nonneg _ _ _) (kernel_total _ _ ha) _
  obtain ⟨l, hx, hx'⟩ := hs (max m r) (hr₀.trans (le_max_right _ _))
    (max_le (hm.trans (by norm_num)) hr₁)
  obtain ⟨hl, hl'⟩ := max_le_iff.mp hx
  refine ⟨l, ?_, reads_orientation d J hd u ha hc hgraph i j l hl G
    (reads_flag d J hd u ha hc hg l hl')⟩
  have h₁ : m ≤ g + r := by
    have he := (gap_le_joint (startLaw u ha) G (X i) (X j)).trans
      (add_le_add_right hr _)
    rw [gap_eq (fun _ => True)] at he
    simpa only [true_and, startLaw, m, g] using he
  have h₂ : max m r ≤ g + r := max_le h₁ (le_add_of_nonneg_left hp.le)
  have h₃ := mul_nonneg (sub_nonneg.mpr (hf hp)) (sub_nonneg.mpr hC)
  change d l ≤ g * C
  change 0 ≤ (g - γ) * (C - 2) at h₃
  linarith only [h₂, hx', h₃, hγ]

end
end SFM.RelativeGain
