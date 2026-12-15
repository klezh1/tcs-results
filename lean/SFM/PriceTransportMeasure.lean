module

public import SFM.PriceTransportRational

/-!
# Measuring every cap of a pilot

One fixed address list pays for all mixtures on all orders. A radius
is required to be rational for exact implementation by the finite
sign menu. The geometric construction has this property whenever
the top of the scale is chosen rationally.
-/

@[expose] public section
namespace SFM.PriceTransport
open Finset MeasuredSample Pass Path Interleave
open scoped Classical
noncomputable section

variable {α β ι T : Type}

theorem read_list [Fintype α] [DecidableEq α] {h : History α}
    {q : ℕ} {D : Decoder α β} {v : Goal α β} (l : History α)
    (hv : Compiles (l ++ h) q D v) : Compiles h (q + l.length) D v := by
  induction l generalizing q with
  | nil => simpa only [List.nil_append, List.length_nil, Nat.add_zero] using hv
  | cons a l ih =>
    rw [List.cons_append] at hv
    rw [List.length_cons, show q + (l.length + 1) = q+1+l.length by omega]
    exact ih (Compiles.ask a hv)

namespace Pilot
variable (p : Pilot ι)

def Rational := ∀ n < p.len, ∃ c : ℚ, p.radius n = (c : ℝ)

variable [DecidableEq α] (A : ι → Finset α) (P : Finset α) (u v : List ι)

def corners (n : ℕ) : History α :=
  let U := cover A (front [u] (p.mask n))
  let V := cover A (back [u] (p.mask n))
  [P, P ∪ U, P ∪ V, P ∪ U ∪ V]

def reads : History α := (List.range p.len).flatMap (p.corners A P u)

theorem reads_length : (p.reads A P u).length = 4 * p.len := by
  have h (l : List ℕ) : (l.flatMap (p.corners A P u)).length = 4 * l.length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons, List.length_append, ih]
      simp [corners, mul_add, add_comm]
  exact (h _).trans (by rw [List.length_range])

variable {h : History α} [Fintype α]

theorem volume_measured (hh : p.reads A P u ⊆ h) (n : ℕ) (hn : n < p.len) :
    Measured h (fun f => volume A P [u] (p.mask n) f) := by
  have hc : p.corners A P u n ⊆ h := fun {_} hq =>
    hh (List.mem_flatMap.mpr ⟨n,List.mem_range.mpr hn,hq⟩)
  let U := cover A (front [u] (p.mask n))
  let V := cover A (back [u] (p.mask n))
  change [P, P ∪ U, P ∪ V, P ∪ U ∪ V] ⊆ h at hc
  exact (((Measured.entry (hc (by simp : P ∪ U ∈ _))).add
    (Measured.entry (hc (by simp : P ∪ V ∈ _)))).sub
      (Measured.entry (hc (by simp : P ∈ _)))).sub
        (Measured.entry (hc (by simp : P ∪ U ∪ V ∈ _)))

theorem cap_measured (hr : p.Rational) (hh : p.reads A P u ⊆ h) :
    Measured h (p.cap A P u) := by
  have hm : Measured h (fun f =>
      ∑ n ∈ range p.len, p.radius n * volume A P [u] (p.mask n) f) := by
    apply Choice.measured_sum (w := fun n f => p.radius n * volume A P [u] (p.mask n) f)
    intro n hn
    obtain ⟨c,hc⟩ := hr n (mem_range.mp hn)
    simp only [hc]
    exact (p.volume_measured A P u hh n (mem_range.mp hn)).scale c
  unfold cap
  simpa only [Nat.cast_ofNat] using hm.mul_nat 2

theorem term_measured (hr : p.Rational) (hh : p.reads A P u ⊆ h)
    (hu : u.Perm v) (j : p.Step) : Measured h (p.term A P u v id j) := by
  obtain ⟨c,hc⟩ := hr j.1 j.1.isLt
  have hv : (order u v j.2).Perm u := by
    unfold order
    split
    · exact List.Perm.refl _
    · exact hu.symm
  have he : p.term A P u v id j =
      fun f => (c : ℝ) * volume A P [u] (p.mask j.1) f := by
    funext f
    rw [term, hc, volume_eq p.mask u A P hv]
    rfl
  rw [he]
  exact (p.volume_measured A P u hh j.1 j.1.isLt).scale c

end Pilot

theorem rational_board [Fintype T] [DecidableEq T] {D : T → T → ℝ}
    (hd : Anchor.Geometry univ D) {L : ℕ} (hl : 0 < L)
    (H : ℚ) (hh : 0 < H) (ht : ∀ i j, D i j ≤ (H : ℝ))
    (hb : ∀ i j, i ≠ j → (H : ℝ) / 2^L ≤ D i j) :
    ∃ g : Fields T D L, ∀ (tile : ι → T) (t : ℝ), (g.pilot tile t).Rational := by
  obtain ⟨g,hg⟩ := construct_exact hd hl (show (0 : ℝ) < H by exact_mod_cast hh) ht hb
  refine ⟨g, fun tile t n hn => ?_⟩
  let a := (Board.number.symm (show Fin (Board.total (Sparse.Slot (Fintype.card T)) L
    (bins (Fintype.card T))) from ⟨n,hn⟩)).1
  refine ⟨H / 2 ^ a.val, ?_⟩
  change (if h : n < Board.total _ _ _ then g.height (Board.number.symm ⟨n,h⟩).1 else 1) = _
  change n < Board.total (Sparse.Slot (Fintype.card T)) L (bins (Fintype.card T)) at hn
  rw [dite_eq_left hn, hg]
  simp only [a, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]

end
end SFM.PriceTransport
