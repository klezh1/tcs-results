module

public import JRP.Upper.Folds
public import JRP.Upper.Project
public import JRP.Upper.OrderPrices

/-!
A non-dyadic calendar needs at most one date per distinct release.
The sorted releases admit an order-preserving embedding into the least
dyadic calendar that contains them. All fractional mass stays between
the encoded endpoints, so padding causes no loss for any price.
-/

@[expose] public section
namespace JRP.Upper
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {T K w : ℕ} {x : Table ι} {lo hi : ι → ℕ} {A : Finset ι}

omit [Fintype ι] [DecidableEq ι] in
private theorem interval_ok (hK : 0 < K) (hx : ∀ i ∈ A, K ≤ total T x i)
    (hs : ∀ i ∈ A, ∀ t < T, 0 < x t i → lo i ≤ t ∧ t ≤ hi i) :
    ∀ i ∈ A, lo i < T ∧ lo i ≤ hi i := by
  intro i ha
  have hx' := (hK.trans_le (hx i ha)).ne'
  unfold total mass at hx'
  obtain ⟨t, ht, he⟩ := exists_ne_zero_of_sum_ne_zero hx'
  have hp := hs i ha t (mem_range.mp ht) (Nat.pos_of_ne_zero he)
  exact ⟨hp.1.trans_lt (mem_range.mp ht), hp.1.trans hp.2⟩

/-- The same integer marginal table, even with surplus service, gives
one schedule against an arbitrary family of common order prices. -/
theorem marginal_round {σ : Type*} {f : σ → Rate ι} (hf : ∀ p, OK (f p))
    (hw : min T A.card ≤ 2^(2^(2^w))) (hK : 0 < K)
    (hx : ∀ i ∈ A, K ≤ total T x i)
    (hs : ∀ i ∈ A, ∀ t < T, 0 < x t i → lo i ≤ t ∧ t ≤ hi i) :
    Serves T K (fun p _ => f p) A (fun i t => lo i ≤ t ∧ t ≤ hi i)
      (fun p => 128*(w+3) * frac T (fun _ => f p) x) := by
  rcases A.eq_empty_or_nonempty with he | hn
  · subst A
    exact ⟨fun _ => 0, by simp, fun p => by simp [paid, crew, (hf p).nil]⟩
  let R := A.image lo
  have hR : R.Nonempty := hn.image _
  have hl := interval_ok hK hx hs
  have hRT (t : ℕ) (ht : t ∈ R) : t < T := by
    obtain ⟨i, ha, rfl⟩ := mem_image.mp ht
    exact (hl i ha).1
  have hlast : R.sup id < T := by
    obtain ⟨t, ht, he⟩ := exists_mem_eq_sup R hR id
    rw [he]
    exact hRT t ht
  let h := padHeight R.card
  let U := 2^h
  have hsize : R.card ≤ T :=
    (card_le_card (show R ⊆ range T from fun t ht => mem_range.mpr (hRT t ht))).trans_eq
      (card_range T)
  have hU : R.card ≤ U := padHeight_spec _
  have hh : h ≤ 2^(2^w) := padHeight_le ((le_min hsize card_image_le).trans hw)
  let y := press T R x
  have hty (i : ι) (ha : i ∈ A) : total U (trim K y) i = K :=
    trim_total ((hx i ha).trans_eq (press_total hR hU).symm)
  have hsy (i : ι) (ha : i ∈ A) (k : ℕ) (_ : k < U) (hp : 0 < trim K y k i) :
      ordDay R (lo i) ≤ k ∧ k ≤ ordDay R (hi i) :=
    press_legal (hs i ha) (hp.trans_le (trim_le K y k i))
  have hd := dyadic_round (h := h) (w := w) (lo := fun i => ordDay R (lo i))
    (hi := fun i => ordDay R (hi i)) hf hK hh hty hsy
  have hcost (p : σ) := (trim_price (hf p) U K y).trans (press_price (hf p) T U R x)
  apply serves_map (fun p => chrono_const (hf p)) (actual R)
    (hd.more (fun p => Nat.mul_le_mul_left _ (hcost p)))
  intro i ha k _ hk
  have ht := actual_ok (mem_image_of_mem lo ha) (hl i ha).2 hk
  exact ⟨ht.2.2.trans_lt hlast, ht.1, ht.2.1⟩

end
end JRP.Upper
