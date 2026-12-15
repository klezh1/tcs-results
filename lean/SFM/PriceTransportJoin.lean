module

public import SFM.PriceTransportSeries

/-!
# Combining an absolute and an adjustment sampler

A fresh unbiased bit selects one source. Doubling each reading
preserves both first moments. The absolute cap already allows this
factor. Neither the public toss nor its decoding needs access to the
other source's measured scale.
-/

@[expose] public section
namespace SFM.PriceTransport.PairDraw
open Finset Slab SlabSlack MeasuredSample
open scoped Classical
noncomputable section

variable {α Ω I J : Type}

def transform (a : PairDraw Ω I) (e : I → J) (c : ℚ) : PairDraw Ω J where
  n := a.n
  prob := a.prob
  record := a.record
  left x k := e (a.left x k)
  right x k := e (a.right x k)
  coeff x k := c * a.coeff x k

theorem transform_timed [Fintype α] [DecidableEq α] {h : History α} {q b : ℕ}
    {a : PairDraw (Table α) I} (ha : Timed h q b (reader α I) a.payoff)
    (e : I → J) (c : ℚ) :
    Timed h q b (reader α J) (a.transform e c).payoff := by
  refine ha.post (d := 0) (e := 0) (k := fun x _ g => g ((e x.1.1,e x.1.2),c*x.2)) ?_
  intro l _ z hz
  exact timed_pair (x := e z.1.1) (y := e z.1.2)
    (Measured.scale c ⟨fun _ => z.2, Public.const l z.2, fun _ => ⟨hz.2,rfl⟩⟩)

def relabel (a : PairDraw Ω I) (e : I → J) : PairDraw Ω J where
  n := a.n
  prob := a.prob
  record := a.record
  left x k := e (a.left x k)
  right x k := e (a.right x k)
  coeff := a.coeff

theorem relabel_timed [Fintype α] [DecidableEq α] {h : History α} {q b : ℕ}
    {a : PairDraw (Table α) I} (ha : Timed h q b (reader α I) a.payoff) (e : I → J) :
    Timed h q b (reader α J) (a.relabel e).payoff := by
  refine ha.post (d := 0) (e := 0) (k := fun x _ g => g ((e x.1.1,e x.1.2),x.2)) ?_
  intro l _ z hz
  exact timed_pair (x := e z.1.1) (y := e z.1.2)
    ⟨fun _ => z.2, Public.const l z.2, fun _ => ⟨hz.2,rfl⟩⟩

theorem relabel_mean [DecidableEq I] [DecidableEq J] (a : PairDraw Ω I) (e : I ↪ J)
    (x : Ω) (i : I) : (a.relabel e).mean x (e i) = a.mean x i := by
  apply sum_congr rfl
  intro k _
  by_cases hl : i = a.left x k <;> by_cases hr : i = a.right x k <;>
    simp only [value,relabel,signedPair,e.injective.eq_iff,hl,hr,ite_true,ite_false]

variable (a b : PairDraw Ω I)

def half : PairDraw Ω I :=
  make (fun x k => (1/2:ℝ) * Sum.elim (a.prob x) (b.prob x) k)
    (fun _ _ => 0) (fun x => Sum.elim (a.left x) (b.left x))
    (fun x => Sum.elim (a.right x) (b.right x))
    (fun x => Sum.elim (a.coeff x) (b.coeff x))

def subtract := half (a.transform id 2) (b.transform id (-2))

theorem half_payoff (a b : PairDraw (Table α) I) (f : Table α) (g : Reading I → ℝ) :
    (a.half b).payoff f g =
      1/2 * a.payoff f g + 1/2 * b.payoff f g := by
  rw [half,payoff_make,Fintype.sum_sum_type]
  simp only [payoff,output,Sum.elim_inl,Sum.elim_inr,mul_sum,mul_assoc]

variable {a b} {ν : SlabSlack.Law Ω}

theorem half_valid (ha : a.Valid ν) (hb : b.Valid ν) : (a.half b).Valid ν := by
  apply valid_make
  · rintro x hx (i|j)
    · exact mul_nonneg (by norm_num) (ha.nn x hx i)
    · exact mul_nonneg (by norm_num) (hb.nn x hx j)
  · intro x hx
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,← mul_sum,ha.norm x hx,hb.norm x hx]
    norm_num

theorem subtract_valid (ha : a.Valid ν) (hb : b.Valid ν) : (a.subtract b).Valid ν :=
  half_valid ⟨ha.nn,ha.norm⟩ ⟨hb.nn,hb.norm⟩

theorem subtract_mean [DecidableEq I] (a b : PairDraw Ω I) (x : Ω) (i : I) :
    (a.subtract b).mean x i = a.mean x i - b.mean x i := by
  rw [subtract,half,mean_make,Fintype.sum_sum_type,sub_eq_add_neg,mean,mean,← sum_neg_distrib]
  apply congrArg₂ (·+·)
  · refine sum_congr rfl fun j _ => ?_
    change (1/2:ℝ) * a.prob x j * signedPair (a.left x j) (a.right x j)
      (((2:ℚ):ℝ)*a.coeff x j) i = a.prob x j * a.value x j i
    simp only [value,Rat.cast_ofNat,signedPair]
    split_ifs <;> ring
  · refine sum_congr rfl fun j _ => ?_
    change (1/2:ℝ) * b.prob x j * signedPair (b.left x j) (b.right x j)
      (((-2:ℚ):ℝ)*b.coeff x j) i = -(b.prob x j * b.value x j i)
    simp only [value,Rat.cast_neg,Rat.cast_ofNat,signedPair]
    split_ifs <;> ring

theorem subtract_bound {M : ℝ} {x : Ω} {D : I → I → ℝ}
    (ha : ∀ i, 2 * (|a.coeff x i| * D (a.left x i) (a.right x i)) ≤ M)
    (hb : ∀ i, 2 * (|b.coeff x i| * D (b.left x i) (b.right x i)) ≤ M)
    (i : Fin (a.subtract b).n) :
    let d := a.subtract b
    |d.coeff x i| * D (d.left x i) (d.right x i) ≤ M := by
  let e := Fintype.equivFin (Fin a.n ⊕ Fin b.n)
  change |Sum.elim ((a.transform id 2).coeff x) ((b.transform id (-2)).coeff x) (e.symm i)| *
    D (Sum.elim (a.left x) (b.left x) (e.symm i)) (Sum.elim (a.right x) (b.right x) (e.symm i)) ≤ M
  cases e.symm i with
  | inl j => simpa [transform,abs_mul,mul_assoc] using ha j
  | inr j => simpa [transform,abs_mul,mul_assoc] using hb j

theorem subtract_timed [Fintype α] [DecidableEq α] {h : History α} {q b d e : ℕ}
    {x y : PairDraw (Table α) I}
    (hx : Timed h q b (reader α I) x.payoff) (hy : Timed h d e (reader α I) y.payoff) :
    Timed h (max q d) (max b e + 1) (reader α I) (x.subtract y).payoff := by
  have ha := (transform_timed hx id 2).mono (le_max_left q d) (le_max_left b e)
  have hb := (transform_timed hy id (-2)).mono (le_max_right q d) (le_max_right b e)
  refine (Timed.ratio (Measured.nat h 1) (Measured.nat h 2) ha hb).congr ?_
  intro f _ g
  rw [subtract,half_payoff]
  norm_num [SampleGrid.Program.fraction]

end
end SFM.PriceTransport.PairDraw
