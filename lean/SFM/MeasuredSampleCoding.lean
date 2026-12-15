module

public import SFM.MeasuredSampleScale
public import SFM.PriceTransportSimultaneous

/-!
# Binary coding of projected representatives

A fixed binary code for the projected label separates all active
representatives from each other and the dummy. The correction concerns
projected prices. Accordingly no order inside a single fiber has to be
recovered by the binary sorting passes.
-/

@[expose] public section
namespace SFM.MeasuredSample.Mesh

open Finset SignBase CountSort Competitor PriceTransport Interleave
open scoped Classical
noncomputable section

variable {ι β δ : Type} [Fintype ι] [DecidableEq ι]
    [LinearOrder β] [LinearOrder δ]

def depth (ι : Type) [Fintype ι] := Nat.clog 2 (Fintype.card ι+1)

def code (ι : Type) [Fintype ι] : Option ι ↪ (Fin (depth ι) → Bool) :=
  (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_option, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    exact Nat.le_pow_clog (by decide) _)).some

def column (ι : Type) [Fintype ι] (n : ℕ) (a : Option ι) :=
  if h : n < depth ι then code ι a ⟨n,h⟩ else false

def binary (r : ι → Option ι) : PriceTransport.Pilot ι where
  len := depth ι
  mask n i := column ι n (r i)
  radius _ := 1
  pos _ _ := zero_lt_one

variable (r : ι → Option ι) (s : ι ↪ β)

omit [DecidableEq ι] in
theorem separates (u : List ι) : Path.Separates (binary r).mask u r (binary r).len := by
  intro i _ j _ h
  apply (code ι).injective
  funext a
  simpa only [binary, column, dite_eq_left a.isLt] using h a.val a.isLt

omit [DecidableEq ι] in
theorem rational : (binary r).Rational :=
  fun _ _ => ⟨1, Rat.cast_one.symm⟩

omit [DecidableEq ι] in
theorem order_perm (t : ι ↪ δ) : (Bucket.ordered s univ).Perm (Bucket.ordered t univ) :=
  (List.perm_ext_iff_of_nodup (Bucket.ordered_nodup _ _) (Bucket.ordered_nodup _ _)).mpr
    (fun _ => by simp)

omit [DecidableEq ι] in
theorem order_length : (Bucket.ordered s univ).length ≤ 2 ^ depth ι :=
  (List.Nodup.length_le_card (Bucket.ordered_nodup s _)).trans
    ((Nat.le_succ _).trans (Nat.le_pow_clog (by decide) _))

omit [Fintype ι] [DecidableEq ι] in
theorem atoms : ∀ i j : ι, i ≠ j → Disjoint (Bucket.atom i) (Bucket.atom j) := by
  intro i j h
  simp [Bucket.atom, h]

private theorem scan_list (s : ι ↪ β) (f : Table ι) (z : ι → ℝ)
    (u : List ι) (hu : u.Pairwise fun i j => s i < s j) (P : Finset ι)
    (hp : ∀ j ∈ u, ∀ a, a ∈ P ↔ s a < s j ∧ a ∉ u) :
    scan Bucket.atom (price Bucket.atom f z) P u =
      ∑ i ∈ u.toFinset, greedyOn s f univ i * z i := by
  induction u generalizing P with
  | nil => simp [scan]
  | cons i u ih =>
    obtain ⟨hi,hu⟩ := List.pairwise_cons.mp hu
    have hn : i ∉ u := fun e => (hi i e).false
    have he : P = prior s i := by
      ext j
      rw [hp i List.mem_cons_self, mem_prior]
      refine ⟨And.left, fun e => ⟨e, ?_⟩⟩
      rintro h
      rcases List.mem_cons.mp h with rfl | h
      · exact e.false
      · exact (hi _ h).not_ge e.le
    have ht : ∀ j ∈ u, ∀ a, a ∈ P ∪ Bucket.atom i ↔ s a < s j ∧ a ∉ u := by
      intro j hj a
      rw [mem_union, hp j (List.mem_cons_of_mem i hj)]
      by_cases ha : a = i
      · subst a
        simp [Bucket.atom, hi j hj, hn]
      · simp [Bucket.atom, ha]
    rw [scan, ih hu _ ht, List.toFinset_cons, sum_insert (by simpa using hn)]
    congr 1
    rw [price, Bucket.atom, union_comm, singleton_union, he]
    rfl

theorem coordinate (f : Table ι) (j : Option ι) :
    Pass.coordinate Bucket.atom ∅ r f (Bucket.ordered s univ) j =
      Travel.pushed r (greedyOn s f univ) j := by
  rw [Pass.coordinate, scan_list s _ _ _ (Bucket.ordered_pairwise _ _) _ (by simp)]
  have he : (Bucket.ordered s univ).toFinset = univ := by ext; simp
  rw [he, Travel.pushed]
  exact sum_congr rfl fun i _ => by simp [eq_comm]

def markers (ι : Type) [Fintype ι] (n : ℕ) :=
  (univ : Finset (Option ι)).filter fun a => column ι n a

theorem volume (f : Table ι) (n : ℕ) :
    Pass.volume Bucket.atom ∅ [Bucket.ordered s univ] ((binary r).mask n) f =
      cutWidth (collapse r f) (markers ι n) := by
  have he : (binary r).mask n = fun i => decide (r i ∈ markers ι n) := by
    funext i
    simp [binary, markers]
  have hq (A : Finset (Option ι)) :
      quotient Bucket.atom ∅ (Bucket.ordered s univ) r f A = collapse r f A - f ∅ := by
    have h : expand Bucket.atom (Bucket.ordered s univ) r A = fiber r A := by
      ext i
      simp [expand_mem, Bucket.atom]
    rw [quotient, empty_union, h]
    rfl
  rw [he, volume_quotient]
  simp only [cutWidth, hq]
  ring

def charge (s : ι ↪ β) (f : Table ι) :=
  (binary r).cap Bucket.atom ∅ (Bucket.ordered s univ) f

theorem charge_bound (f : Table ι) :
    charge r s f ≤ 2 * (depth ι : ℝ) * Bucket.maxWidth (collapse r f) := by
  rw [charge, PriceTransport.Pilot.cap, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  calc
    _ ≤ ∑ _j ∈ range (binary r).len, Bucket.maxWidth (collapse r f) := by
      refine sum_le_sum fun j _ => ?_
      rw [volume, show (binary r).radius j = 1 from rfl, one_mul]
      exact le_sup' (cutWidth _) (mem_univ _)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; rfl

end
end SFM.MeasuredSample.Mesh
