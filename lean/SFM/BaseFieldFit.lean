module

public import SFM.BaseFieldRunTiles
public import SFM.PriceTransportMeasure
public import SFM.Layers
import Mathlib.Tactic.Positivity

/-!
# A transport pilot for the occupied tiles

Only pairs in the reference list are needed. Keep the last radius
at least twice the representative error, covering even formal outcomes
in which the two atoms have the same tile. A rational initial height in
an open interval suffices regardless of the public mesh scale.
-/

@[expose] public section
noncomputable section

namespace SFM.PriceTransport.Pilot
open Finset Interleave Pass SFM.PriceTransport.Path SlabSlack

variable {α ι I Ω : Type*} (p : Pilot ι)

def FitsOn (u : List ι) (d : ι → ι → ℝ) :=
  ∀ n < p.len, ∀ i ∈ u, ∀ j ∈ u, (∀ k < n, p.mask k i = p.mask k j) →
    d i j ≤ p.radius n

variable [DecidableEq α] (A : ι → Finset α) (P : Finset α) (u v : List ι)
  [DecidableEq ι] [Fintype ι] (π : ι → I) (x : I) (f : Ω → Finset α → ℝ)
  {ν : SlabSlack.Law Ω}

theorem bound_on (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hf : ∀ o ∈ ν.support, IsSubmodular (f o))
    (record : Ω → p.Outcome → ℕ) (h : u.Perm v) (D : I → I → ℝ)
    (hd : p.FitsOn u (fun i j ↦ D (π i) (π j)))
    (o : Ω) (ho : o ∈ ν.support) (a : Fin (p.draw A P u v π x f record).n) :
    |(p.draw A P u v π x f record).coeff o a| *
      D ((p.draw A P u v π x f record).left o a)
        ((p.draw A P u v π x f record).right o a) ≤ p.cap A P u (f o) := by
  rw [← p.total A P u v f h o]
  refine (p.mix_valid A P u v π x f ha hf).bound D ?_ x record o ho a
  intro j o ho k
  have hm : (order u v j.2).Perm u := by
    rw [order]
    split
    · exact List.Perm.refl _
    · exact h.symm
  exact Pass.bound _ _ _ _ _ _ _ _ _ D (p.pos j.1 j.1.isLt).le
    (fun _ hw _ hi _ hj ↦ hd j.1 j.1.isLt _
      (hm.mem_iff.mp (Path.mem p.mask _ hw hj)) _
      (hm.mem_iff.mp (Path.mem p.mask _ hw hi)) (agree p.mask _ hw hj hi))
    (by simp [sign]; split <;> simp) o
    (mass_nonneg (hf o ho) _ (Pass.disjoint A _ _ ha)) k

end SFM.PriceTransport.Pilot

namespace SFM.BaseField.Slots.RunTiles
open Finset PriceTransport Layers

variable {J : Type*} {ι B X : Type} [DecidableEq X] [Fintype X] {L R : List ι}
    {s : ι → B} {σ : B → J} (T : RunTiles L R s σ X) {D : B → B → ℝ} {E : ℝ}

/-- Add the two representative errors on distinct tiles. -/
def padded (D : B → B → ℝ) (E : ℝ) (i j : X) :=
  if i = j then 0 else D (T.rep i) (T.rep j) + 2 * E

omit [Fintype X] in
theorem padded_metric (hD : IsPseudometric D) (he : 0 ≤ E) :
    IsPseudometric (T.padded D E) := by
  constructor
  · intro i
    simp [padded]
  · intro i j
    simp only [padded,eq_comm (a := j) (b := i),hD.symm (T.rep j) (T.rep i)]
  · intro i j k
    by_cases hij : i = j
    · subst j
      simp [padded]
    by_cases hjk : j = k
    · subst k
      simp [padded]
    rw [padded,padded,padded,ite_eq_right hij,ite_eq_right hjk]
    split
    · exact add_nonneg (add_nonneg (hD.nonneg _ _) (by positivity))
        (add_nonneg (hD.nonneg _ _) (by positivity))
    · linarith only [he,hD.triangle (T.rep i) (T.rep j) (T.rep k)]

theorem geometry (hn : L ++ R ≠ []) (hD : IsPseudometric D) (he : 0 ≤ E) :
    Anchor.Geometry univ (T.padded D E) := by
  obtain ⟨x,_⟩ := List.exists_mem_of_ne_nil _ hn
  have hp := T.padded_metric hD he
  exact ⟨⟨T.r x,mem_univ _⟩, fun i _ ↦ hp.self i, fun i _ j _ ↦ hp.symm i j,
    fun i _ j _ k _ ↦ hp.triangle i j k⟩

omit [Fintype X] in
theorem padded_le (hD : IsPseudometric D) (he : 0 ≤ E) (i j : X) :
    T.padded D E i j ≤ D (T.rep i) (T.rep j) + 2 * E := by
  rw [padded]
  split
  · exact add_nonneg (hD.nonneg _ _) (by positivity)
  · exact le_rfl

/-- A dyadic board with rational radii. The floor of the board can
be made slightly larger than one representative error. -/
theorem board (hn : L ++ R ≠ []) (hD : IsPseudometric D) (he : 0 < E)
    {m : ℕ} (hm : 0 < m) (hmax : ∀ i j, D i j + 2 * E ≤ 2^m * E) :
    ∃ g : Fields X (T.padded D E) m,
      (∀ t, (g.pilot T.r t).Rational) ∧
      ∀ t n, n < (g.pilot T.r t).len → 2 * E ≤ (g.pilot T.r t).radius n := by
  have hpow : 0 < (2:ℝ)^m := by positivity
  have hb : 2^m * E < 2^m * (2 * E) :=
    mul_lt_mul_of_pos_left (by linarith only [he]) hpow
  obtain ⟨H,hlo,hhi⟩ := exists_rat_btwn hb
  have hh := (mul_pos hpow he).trans hlo
  have ht (i j : X) : T.padded D E i j ≤ (H : ℝ) :=
    (T.padded_le hD he.le i j).trans ((hmax _ _).trans hlo.le)
  have hf (i j : X) (hij : i ≠ j) : (H : ℝ) / 2^m ≤ T.padded D E i j := by
    rw [padded,ite_eq_right hij]
    refine le_trans ?_ (le_add_of_nonneg_left (hD.nonneg _ _))
    rw [div_le_iff₀ hpow,mul_comm]
    exact hhi.le
  obtain ⟨g,hg⟩ := construct_exact (T.geometry hn hD he.le) hm hh ht hf
  refine ⟨g,?_,?_⟩
  · intro t n hn'
    let a := (Board.number.symm (show Fin (Board.total (Sparse.Slot (Fintype.card X)) m
      (bins (Fintype.card X))) from ⟨n,hn'⟩)).1
    refine ⟨H / 2 ^ a.val, ?_⟩
    change (if h : n < Board.total _ _ _ then g.height (Board.number.symm ⟨n,h⟩).1 else 1) = _
    change n < Board.total (Sparse.Slot (Fintype.card X)) m (bins (Fintype.card X)) at hn'
    rw [dite_eq_left hn', hg]
    simp only [a, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
  · intro t n hn'
    obtain ⟨a,ha⟩ := Board.number.surjective (show Fin (Board.total
      (Sparse.Slot (Fintype.card X)) m (bins (Fintype.card X))) from ⟨n,hn'⟩)
    have ha' : (Board.number a).val = n := congrArg Fin.val ha
    rw [← ha',Board.radius_number,hg,le_div_iff₀ (by positivity)]
    have hp : (2:ℝ)^(a.1.val+1) ≤ 2^m :=
      pow_le_pow_right₀ (by norm_num) a.1.isLt
    rw [pow_succ] at hp
    linarith only [mul_le_mul_of_nonneg_right hp he.le,hlo]

theorem fits_on (hD : IsPseudometric D)
    (herr : ∀ x ∈ L ++ R, D (s x) (T.rep (T.r x)) ≤ E)
    {m : ℕ} (g : Fields X (T.padded D E) m)
    {t : ℝ} (ht : 0 < t ∧ t ≤ 1)
    (hrad : ∀ n < (g.pilot T.r t).len, 2 * E ≤ (g.pilot T.r t).radius n) :
    (g.pilot T.r t).FitsOn (L ++ R) (fun i j ↦ D (s i) (s j)) := by
  intro n hn i hi j hj hs
  have hp := g.fits T.r t ht n hn i j hs
  have hc : D (s i) (s j) ≤ D (T.rep (T.r i)) (T.rep (T.r j)) + 2 * E := by
    have ht' := hD.triangle (s i) (T.rep (T.r i)) (s j)
    have ht'' := hD.triangle (T.rep (T.r i)) (T.rep (T.r j)) (s j)
    rw [hD.symm (T.rep (T.r j)) (s j)] at ht''
    linarith only [herr i hi,herr j hj,ht',ht'']
  apply hc.trans
  by_cases he : T.r i = T.r j
  · rw [he,hD.self,zero_add]
    exact hrad n hn
  · change T.padded D E (T.r i) (T.r j) ≤ _ at hp
    rwa [padded,ite_eq_right he] at hp

theorem signature_board {Z : Type} {N : ℕ} {a b u C : ℝ} {q : B → ℝ}
    {z : Z → B → ℝ} (U : RunTiles L R s (signature N b u q z) X)
    (t : Tracks N a b u q z)
    (hn : L ++ R ≠ []) (hD : IsPseudometric D) (hc : 1 ≤ C)
    (hd : ∀ i j, ∃ w, D i j ≤ C * |z w i - z w j|) {m : ℕ} (hm : 0 < m)
    (hmax : ∀ i j, D i j + 2 * (C * u) ≤ 2^m * (C * u)) :
    ∃ g : Fields X (U.padded D (C * u)) m,
      (∀ v, (g.pilot U.r v).Rational) ∧
      ∀ v, 0 < v ∧ v ≤ 1 →
        (g.pilot U.r v).FitsOn (L ++ R) (fun i j ↦ D (s i) (s j)) ∧
        PriceTransport.Path.Separates (g.pilot U.r v).mask (L ++ R) U.r
          (g.pilot U.r v).len := by
  have hp := mul_pos (zero_lt_one.trans_le hc) t.positive
  obtain ⟨g,hg,hr⟩ := U.board hn hD hp hm hmax
  have herr (x : ι) (hx : x ∈ L ++ R) : D (s x) (U.rep (U.r x)) ≤ C * u :=
    t.tile (zero_le_one.trans hc) hd _ _ (U.agree x hx).symm
  exact ⟨g,hg,fun v hv ↦ ⟨U.fits_on hD herr g hv (hr v),g.separates U.r v hv _⟩⟩

end SFM.BaseField.Slots.RunTiles
end

