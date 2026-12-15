module

public import SFM.PriceTransportPath

/-!
# A simultaneous transport sampler for arbitrary interleavings

A pilot consists only of masks, one radius per mask, and a length.
Its cap is measured in a reference order. For every pair of actual
orders on the same labels, a single sampled grid cell yields an
estimate of the exact difference. The endpoint distance times the
magnitude of the coefficient is always bounded by that cap.
-/

@[expose] public section
namespace SFM.PriceTransport

open Finset Interleave Pass Path SlabSlack
open scoped Classical
noncomputable section

structure Pilot (ι : Type*) where
  len : ℕ
  mask : ℕ → ι → Bool
  radius : ℕ → ℝ
  pos : ∀ n < len, 0 < radius n

namespace Pilot

variable {α ι I T Ω : Type*} (p : Pilot ι)

/-- The masks assigned before the current pass bound diameters. -/
def Fits (d : ι → ι → ℝ) :=
  ∀ n < p.len, ∀ i j, (∀ k < n, p.mask k i = p.mask k j) → d i j ≤ p.radius n

abbrev Step := Fin p.len × Bool

variable [DecidableEq α] (A : ι → Finset α) (P : Finset α) (u v : List ι)

/-- Each cut can be read by four function evaluations, universally
for all pairs of orders. -/
def cap (f : Finset α → ℝ) :=
  2 * ∑ n ∈ range p.len, p.radius n * volume A P [u] (p.mask n) f

theorem cap_perm (h : v.Perm u) (f : Finset α → ℝ) : p.cap A P v f = p.cap A P u f := by
  unfold cap
  congr 1
  refine sum_congr rfl fun n _ => ?_
  have ht := volume_eq p.mask u A P h n f
  rw [← volume_eq p.mask v A P (List.Perm.refl v) n f, ht]

def order (b : Bool) := if b then u else v

def sign (b : Bool) : ℝ := if b then 1 else -1

variable (π : ι → I) (x : I) (f : Ω → Finset α → ℝ)

def term (j : p.Step) (o : Ω) :=
  p.radius j.1 * volume A P (state p.mask (order u v j.2) j.1) (p.mask j.1) (f o)

def unit (_j : p.Step) (_o : Ω) := (1 : ℝ)

theorem total (h : u.Perm v) (o : Ω) :
    Mixture.total p.unit (p.term A P u v f) o = p.cap A P u (f o) := by
  rw [Mixture.total, Fintype.sum_prod_type, cap, ← Fin.sum_univ_eq_sum_range, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  simp only [Fintype.sum_bool, unit, term, order, Bool.false_eq_true, ↓reduceIte, one_mul,
    volume_eq p.mask u A P h.symm, volume_eq p.mask u A P (List.Perm.refl u), two_mul]

theorem term_nonneg (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (j : p.Step) (o : Ω) (hf : IsSubmodular (f o)) : 0 ≤ p.term A P u v f j o :=
  mul_nonneg (p.pos j.1 j.1.isLt).le
    (mass_nonneg hf _ (Pass.disjoint A _ _ ha))

variable [DecidableEq ι] [Fintype ι]

def part (j : p.Step) : PairDraw Ω I :=
  Pass.draw A P (state p.mask (order u v j.2) j.1) (p.mask j.1) π x f
    (sign j.2) (fun _ _ => 0)

abbrev Outcome := Option (Σ _ : p.Step, Fin (Fintype.card (Option (ι × ι))))

def draw (record : Ω → p.Outcome → ℕ) : PairDraw Ω I :=
  Mixture.mix (p.part A P u v π x f) p.unit (p.term A P u v f) x record

variable {ν : SlabSlack.Law Ω}
variable (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j))
variable (hf : ∀ o ∈ ν.support, IsSubmodular (f o))

include ha hf

theorem mix_valid :
    Mixture.Valid (p.part A P u v π x f) p.unit (p.term A P u v f) ν :=
  ⟨fun _ => Pass.valid _ _ _ _ _ _ _ _ _ _, fun _ _ _ => zero_le_one,
    fun j o ho => p.term_nonneg A P u v f ha j o (hf o ho)⟩

variable (record : Ω → p.Outcome → ℕ)

theorem valid : (p.draw A P u v π x f record).Valid ν :=
  (p.mix_valid A P u v π x f ha hf).mix _ _

theorem bound (h : u.Perm v) (D : I → I → ℝ) (hd : p.Fits (fun i j => D (π i) (π j)))
    (o : Ω) (ho : o ∈ ν.support) (a : Fin (p.draw A P u v π x f record).n) :
    |(p.draw A P u v π x f record).coeff o a| *
      D ((p.draw A P u v π x f record).left o a)
        ((p.draw A P u v π x f record).right o a) ≤ p.cap A P u (f o) := by
  rw [← p.total A P u v f h o]
  refine (p.mix_valid A P u v π x f ha hf).bound D ?_ x record o ho a
  intro j o ho k
  exact Pass.bound _ _ _ _ _ _ _ _ _ D (p.pos j.1 j.1.isLt).le
    (fun _ hw _ hi _ hj => hd j.1 j.1.isLt _ _ (agree p.mask _ hw hj hi))
    (by simp [sign]; split <;> simp) o
    (mass_nonneg (hf o ho) _ (Pass.disjoint A _ _ ha)) k

omit ha hf in
theorem part_zero (j : p.Step) (o : Ω) (hz : p.term A P u v f j o = 0)
    (k : Fin (p.part A P u v π x f j).n) :
    (p.part A P u v π x f j).coeff o k = 0 :=
  Pass.zero _ _ _ _ _ _ _ _ _ o
    ((mul_eq_zero.mp hz).resolve_left (p.pos j.1 j.1.isLt).ne') k

omit ha hf in
theorem zero (o : Ω) (h : u.Perm v) (hz : p.cap A P u (f o) = 0)
    (k : Fin (p.draw A P u v π x f record).n) :
    (p.draw A P u v π x f record).coeff o k = 0 := by
  suffices H : ∀ t, Mixture.coeff (p.part A P u v π x f) p.unit (p.term A P u v f) o t = 0
    from H ((Fintype.equivFin p.Outcome).symm k)
  rintro (_ | ⟨j,a⟩)
  · rfl
  · rw [Mixture.coeff, total _ _ _ _ _ _ h, hz, mul_zero]

variable [DecidableEq I]

omit hf in
private theorem telescope (hu : u.Nodup) (h : u.Perm v)
    (o : Ω) (hfo : IsSubmodular (f o)) (i : I) (b : Bool) :
    ∑ n : Fin p.len, (p.part A P u v π x f (n,b)).mean o i =
      sign b * (coordinate A P π (f o) (order u v b) i -
        coordinate A P π (f o) (state p.mask (order u v b) p.len).flatten i) := by
  let g (n : ℕ) := coordinate A P π (f o) (state p.mask (order u v b) n).flatten i
  have hn : (order u v b).Nodup := by
    unfold order
    split
    · exact hu
    · exact h.nodup_iff.mp hu
  calc
    _ = ∑ n : Fin p.len, sign b * (g n - g (n + 1)) := by
      refine sum_congr rfl fun n _ => ?_
      exact Pass.mean_eq _ _ _ _ _ _ _ _ _ ha (nodup _ _ hn n) o hfo i
    _ = _ := by
      rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun n => g n - g (n+1)), sum_range_sub']
      simp only [g, start]

theorem mean_of_terminal (hu : u.Nodup) (h : u.Perm v)
    (o : Ω) (ho : o ∈ ν.support) (i : I)
    (he : coordinate A P π (f o) (state p.mask u p.len).flatten i =
      coordinate A P π (f o) (state p.mask v p.len).flatten i) :
    (p.draw A P u v π x f record).mean o i =
      coordinate A P π (f o) u i - coordinate A P π (f o) v i := by
  refine ((p.mix_valid A P u v π x f ha hf).mean
    (fun j o _ hz => p.part_zero A P u v π x f j o hz) x record o ho i).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [unit, one_mul, Fintype.sum_bool, sum_add_distrib]
  rw [p.telescope A P u v π x f ha hu h o (hf o ho) i true,
    p.telescope A P u v π x f ha hu h o (hf o ho) i false]
  simp only [order, sign, Bool.false_eq_true, ↓reduceIte, he]
  ring

/-- The projected sampler applies to every pair of permutations. -/
theorem mean (hu : u.Nodup) (h : u.Perm v) (hs : Separates p.mask u π p.len)
    (o : Ω) (ho : o ∈ ν.support) (i : I) :
    (p.draw A P u v π x f record).mean o i =
      coordinate A P π (f o) u i - coordinate A P π (f o) v i :=
  p.mean_of_terminal A P u v π x f ha hf record hu h o ho i
    (terminal _ _ _ _ _ _ _ h hs)

/-- When the tile interiors agree, any outputs, including individual
atom labels, can be used for the same sampler. -/
theorem mean_actual [DecidableEq T] (hu : u.Nodup) (h : u.Perm v) (tile : ι → T)
    (hs : Separates p.mask u tile p.len) (hw : Within tile u v)
    (o : Ω) (ho : o ∈ ν.support) (i : I) :
    (p.draw A P u v π x f record).mean o i =
      coordinate A P π (f o) u i - coordinate A P π (f o) v i :=
  p.mean_of_terminal A P u v π x f ha hf record hu h o ho i
    (terminal_actual _ _ _ _ _ _ _ _ h hs hw)

end Pilot
end
end SFM.PriceTransport
