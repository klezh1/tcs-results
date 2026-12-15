module
public import SFM.SparseTile

/-!
# A sparse trial for the recorded two-list sampler

This is the version for use with Plan.windows. The angle, height,
cutoff, clearance, moving support count and tree losses are all derived
from the actual plan and the signed slot comparisons.
-/

@[expose] public section
namespace SFM.Sparse
open Finset Slab PressureAssembly LiveProgress BaseField Parity
noncomputable section

variable {χ ι Z : Type} [Fintype χ] [DecidableEq χ]
  {α σ β Ω : Type*} [Fintype α] [Fintype ι] [Fintype σ]
  [DecidableEq α] [DecidableEq ι] [LinearOrder β] {D : Layout α ι σ}
  {ord : α ↪ β} {t : Slab.Scale ι} {A : Frame D ord t Ω}
  {s : Budget.Scale} {E : Finset χ} {he : E.Nonempty}
  {lift : ι ↪ χ} {w p₀ : ι → ℝ} {raw M : ι → ι → ℝ}
  {d₀ : α → α → ℝ} {l : χ → χ → ℝ} {z : Z → ι → ℝ}
  {n d N : ℕ} {v : Data χ n} {k : FieldIndex n (Fintype.card χ)}
  {a ε ζ r b C c g B : ℝ}
  {P : Plan D.q (angles a ε ζ d v k lift) (count a (span ζ d) r k.1)
    (n^2) (quarter (d+k.1)) (period ζ (d+k.1)) ζ
    (activeSet E lift) (tolerance n) (precision n)}
  {Q : P.Decision A.ν.support (oracle A)}
  {i : Families (count a (span ζ d) r k.1)}
  {I U : Type*} [Fintype I] {J : I → Type*} {T : Tests U}
  {h : A.Positive} {S : ∀ j, A.Setting (J j)}
  {γ δ Y : Type} [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ] [Fintype Y]
  {L : Side α ι (Rows (n^2)) γ} {V : Side α ι (Rows (n^2)) δ}

/-- Opposite fixed positions need no sparse signatures. -/
theorem Series.recorded (H : Series s E he l r a ε ζ b d v)
    (live : Live s lift D.q w raw l r)
    (hw : ∀ j, w j ≤ s.p (-15872000))
    (hM : ∀ x y, basal s w D.q raw x y ≤ M x y ∧
      M x y ≤ max (basal s w D.q raw x y) (s.p (-14911999)))
    (hc : 1 ≤ c) (hz : ∀ x y, ∃ m, M x y ≤ c * |z m x - z m y|)
    (hC : 1 ≤ C) (hl : loss C ε ≤ s.p 1)
    (hb : divisions (Fintype.card χ) a c C ε ≤ B) (hB : B ≤ s.p 1)
    (chart : Chart lift D.q raw (fun x y => A.distance (D.leader x) (D.leader y)) l r C)
    (atoms : Atoms s D d₀ A.distance p₀ lift E r)
    (hs : r ^ 2 * (Eᶜ.card : ℝ) ≤ s.p (-16))
    (sides : Plan.Sides A Q i L V g)
    (slots : ∀ j m, ∀ x ∈ L.tilesOf j m, ∀ y ∈ L.tilesOf j m,
      let R := period ζ (d+k.1) i.1
      Match (R / B) D.q (freshFields lift r a ε ζ d v) x y ∧
        (R ≤ s.n ^ ((-1:ℝ)/3) → Match (R / B) D.q z x y))
    (record : (Plan.windows A Q i).Recording h S L V Y N g) (launch : record.Launch s T)
    (hn : s.n ≤ N) :
    (Plan.windows A Q i).SparseTrial s T h S
      (period ζ (d+k.1) i.1) (weight N (loss C ε) g) := by
  obtain ⟨ha,hj⟩ := count_active i.1.isLt
  have hr := (H.grid.span.height_pos _).trans_le ha.2
  have clr := H.grid.clearance hj hC hr hl
  have hg := (Nat.cast_nonneg _).trans (sides.groupsL 0)
  have hi : i.1.val < d + k.1.val := by omega
  refine trial record launch hn hg (H.fold k) H.grid.span.slope_max hi clr chart atoms
    sides.strip_masks hs ?_
  intro j m x hx y hy
  obtain ⟨fresh,common⟩ := slots j m x hx y hy
  exact (H.tile live chart.pseudo hw hM hc hz clr hb hB fresh common).2

end
end SFM.Sparse
