module

public import SFM.BaseFieldMergePrice
public import SFM.BaseFieldPair
import Mathlib.Tactic.Positivity

/-!
# One tile per occupied signature in each run

The run bit is retained even for signatures shared by the two sides.
Tile representatives and the tile map are chosen from the public
labels. The fixed tile quotient at the actual prefix may use those
representatives in every signed field.
-/

@[expose] public section
noncomputable section
namespace SFM.BaseField.Slots
open Finset Interleave PriceTransport PriceTransport.Pass Competitor

variable {α ι J : Type*} {B X : Type} [DecidableEq X] {L R : List ι} {s : ι → B}
    {σ : B → J}

/-- The type X indexes only occupied tiles. -/
structure RunTiles (L R : List ι) (s : ι → B) (σ : B → J)
    (X : Type) [DecidableEq X] where
  r : ι → X
  rep : X → B
  side : Finset X
  left : ∀ x ∈ L, r x ∈ side
  right : ∀ x ∈ R, r x ∉ side
  onto : ∀ i, ∃ x ∈ L ++ R, r x = i
  agree : ∀ x ∈ L ++ R, σ (rep (r x)) = σ (s x)
  unique : Function.Injective (fun i ↦ (bit side i, σ (rep i)))

namespace RunTiles

theorem exists_tiles {K : Type} (s : ι → B) (σ : B → K)
    (hd : L.Disjoint R) (hn : L ++ R ≠ []) :
    ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X),
      Fintype.card X ≤ (L ++ R).length ∧ Nonempty (RunTiles L R s σ X) := by
  classical
  let key (x : ι) := (decide (x ∈ L), σ (s x))
  let E := (L ++ R).toFinset.image key
  have hs (i : E) : ∃ x ∈ L ++ R, key x = i.val := by
    obtain ⟨x,hx,he⟩ := mem_image.mp i.property
    exact ⟨x,List.mem_toFinset.mp hx,he⟩
  choose src hsrc he using hs
  obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil _ hn
  let lift (x : ι) (hx : x ∈ L ++ R) : E :=
    ⟨key x,mem_image_of_mem _ (List.mem_toFinset.mpr hx)⟩
  let r (x : ι) := if hx : x ∈ L ++ R then lift x hx else lift w hw
  let T := univ.filter (fun i : E ↦ i.val.1 = true)
  have hr (x : ι) (hx : x ∈ L ++ R) : (r x).val = key x := by
    simp only [r,dite_eq_left hx,lift]
  have hrep (i : E) : σ (s (src i)) = i.val.2 := congrArg Prod.snd (he i)
  have hbit (i : E) : bit T i = i.val.1 := by simp [T,bit]
  refine ⟨E,inferInstance,inferInstance,?_,⟨⟨r, s ∘ src,T,?_,?_,?_,?_,?_⟩⟩⟩
  · rw [Fintype.card_coe]
    exact card_image_le.trans (List.toFinset_card_le _)
  · intro x hx
    simp [T,hr x (List.mem_append_left _ hx),key,hx]
  · intro x hx
    have hn' : x ∉ L := fun h ↦ hd h hx
    simp [T,hr x (List.mem_append_right _ hx),key,hn']
  · exact fun i ↦ ⟨src i,hsrc i,Subtype.ext ((hr _ (hsrc i)).trans (he i))⟩
  · intro x hx
    rw [Function.comp_apply,hrep,hr _ hx]
  · intro i j hij
    simp only [Function.comp_apply,hrep,hbit,Prod.mk.eta] at hij
    exact Subtype.ext hij

variable [DecidableEq α] [Fintype X] (T : RunTiles L R s σ X) (A : ι → Finset α)

/-- The exact four-corner mass is the width of the side bit. -/
theorem side_width (f : Finset α → ℝ) (P : Finset α) :
    cutWidth (quotient A P (L ++ R) T.r f) T.side =
      mass f P (cover A L) (cover A R) := by
  have hl : expand A (L ++ R) T.r T.side = cover A L := by
    rw [expand, List.filter_append, List.filter_eq_self.mpr, List.filter_eq_nil_iff.mpr,
      List.append_nil]
    · exact fun x hx ↦ by simp [T.right x hx]
    · exact fun x hx ↦ by simp [T.left x hx]
  have hr : expand A (L ++ R) T.r T.sideᶜ = cover A R := by
    rw [expand, List.filter_append, List.filter_eq_nil_iff.mpr, List.filter_eq_self.mpr,
      List.nil_append]
    · exact fun x hx ↦ by simp [T.right x hx]
    · exact fun x hx ↦ by simp [T.left x hx]
  rw [cutWidth,quotient_empty,quotient,quotient,quotient,hl,hr,expand_univ,
    cover_append,← union_assoc,mass]
  ring

end RunTiles

variable {Z : Type} {N : ℕ} {a b u h : ℝ} {q : B → ℝ} {z : Z → B → ℝ}

omit [DecidableEq X] in
theorem Tracks.pullback (t : Tracks N a b u q z) (e : X → B) :
    Tracks N a b u (q ∘ e) (fun w ↦ z w ∘ e) := by
  refine ⟨t.positive,t.low,t.high,?_⟩
  intro i v
  have ht := t.scores (e i) v
  simp only [score] at ht ⊢
  split <;> split at ht <;> first | exact ht | contradiction

omit [DecidableEq X] in
theorem signature_pullback (N : ℕ) (b u : ℝ) (q : B → ℝ) (z : Z → B → ℝ)
    (e : X → B) (i : X) :
    signature N b u (q ∘ e) (fun w ↦ z w ∘ e) i = signature N b u q z (e i) := by
  funext v
  simp only [signature,score]
  split <;> rfl

def pairFactor (Z : Type) [Fintype Z] (C : ℝ) :=
  128 * (4*C) * (Fintype.card (Option (Z × Bool)) : ℝ)^4

theorem factor_nonneg [Fintype Z] {C : ℝ} (hC : 1 ≤ C) : 0 ≤ pairFactor Z C := by
  have hc := zero_le_one.trans hC
  unfold pairFactor
  positivity

namespace RunTiles
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype X] [DecidableEq α]
    (T : RunTiles L R s (signature N b u q z) X) {F G : Finset B} {i j : B}

theorem count_runs (hl : ∀ x ∈ L, tally N b u q z (s x) = tally N b u q z i)
    (hr : ∀ x ∈ R, tally N b u q z (s x) = tally N b u q z j) (x : X) :
    (CountSort.count (masks N b u (q ∘ T.rep) (fun w ↦ z w ∘ T.rep)) x : ℝ) =
      if x ∈ T.side then (tally N b u q z i : ℝ) else tally N b u q z j := by
  obtain ⟨y,hy,rfl⟩ := T.onto x
  rw [count_sum,signature_pullback,T.agree y hy,← count_sum]
  rcases List.mem_append.mp hy with h | h
  · rw [ite_eq_left (T.left y h),← hl y h]
    rfl
  · rw [ite_eq_right (T.right y h),← hr y h]
    rfl

omit [Fintype Z] in
theorem same_masks (hu : 0 ≤ u) (w : (Z × Bool) × Fin N) (x : ι) (hx : x ∈ L ++ R) :
    T.r x ∈ masks N b u (q ∘ T.rep) (fun v ↦ z v ∘ T.rep) w ↔
      s x ∈ masks N b u q z w := by
  have ht := (signature_iff hu N b q z _ _).mp (T.agree x hx) w
  simp only [masks,Widths.mem_upperSet,score] at ht ⊢
  split <;> split at ht <;> first | exact ht | contradiction

variable (A : ι → Finset α) {f : Finset α → ℝ} {C : ℝ} {D : B → B → ℝ}
    {D' : X → X → ℝ}

/-- The pilot diameter on the actual two-run quotient, charging the
local potential and one mass penalty. No auxiliary orders are needed. -/
theorem local_diameter (t : Tracks N a b u q z) (hh : 0 ≤ h)
    (hf : IsSubmodular f) (P : Finset α)
    (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (hn : (L ++ R).Nodup)
    (hl : ∀ x ∈ L, tally N b u q z (s x) = tally N b u q z i)
    (hr : ∀ x ∈ R, tally N b u q z (s x) = tally N b u q z j)
    (F G : Finset B) (hC : 1 ≤ C) (hD : ∀ i j, ∃ w, D i j ≤ C * |z w i - z w j|)
    (hd : ∀ i j, 0 ≤ D' i j) (hself : ∀ i, D' i i = 0)
    (hcost : ∀ i j, i ≠ j → D' i j ≤ D (T.rep i) (T.rep j) + 2 * C * u) :
    PriceTransport.diameter D' (quotient A P (L ++ R) T.r f) ≤ pairFactor Z C *
      (scanWeighted A s f P N b u h q z F G (L ++ R) +
        u * (|(tally N b u q z i:ℝ)-tally N b u q z j| + 2) *
          mass f P (cover A L) (cover A R)) := by
  have hp : (L ++ R).Pairwise fun i j ↦ Disjoint (A i) (A j) :=
    List.Pairwise.imp (fun {i j} hij ↦ ha i j hij) hn
  have hinj : Function.Injective (fun i ↦ (bit T.side i,
      signature N b u (q ∘ T.rep) (fun w ↦ z w ∘ T.rep) i)) := by
    simp only [signature_pullback]
    exact T.unique
  have ht := diameter_pair (t.pullback T.rep) T.side
    (quotient_submodular A P _ T.r ha hf) (quotient_empty A P _ T.r f)
    (scan_base A T.r hf P hp) (T.count_runs hl hr) hinj hC
    (D := fun i j ↦ D (T.rep i) (T.rep j)) (fun i j ↦ hD _ _) hd hself hcost
  rw [T.side_width] at ht
  apply ht.trans
  rw [mul_assoc _ u,mul_add,← mul_assoc u]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (scanWeighted_energy A T.r s hf P hp hh _ (T.same_masks t.positive.le)) le_rfl)
    (factor_nonneg hC)

end RunTiles
end SFM.BaseField.Slots
end

