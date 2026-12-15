module

public import SFM.BaseFieldRunTiles
public import SFM.PermutationPressure

/-!
# Tile-preserving rearrangements

All stable interleavings and swaps preserve the interior order of
each occupied tile. Collecting a run in any permutation of its tiles
has the same property. The empty second run gives the collection cap.
-/

@[expose] public section
noncomputable section
namespace SFM.PriceTransport.Path
open Finset

variable {ι X : Type*} [DecidableEq X] {r : ι → X} {u v : List ι}

theorem Within.perm (hw : Within r u v) : u.Perm v := by
  classical
  rw [List.perm_iff_count]
  intro i
  have hc (l : List ι) : (l.filter fun j ↦ r j == r i).count i = l.count i := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      by_cases he : j = i
      · subst j
        simp [ih]
      · by_cases ht : r j = r i <;> simp [ht,ih,he]
  rw [← hc u,hw,hc]

theorem Within.symm (hw : Within r u v) : Within r v u := fun x ↦ (hw x).symm

theorem Within.trans {w : List ι} (hu : Within r u v) (hv : Within r v w) : Within r u w :=
  fun x ↦ (hu x).trans (hv x)

/-- The source subsequence in one tile. -/
def fiber (r : ι → X) (u : List ι) (x : X) := u.filter fun i ↦ r i == x

private theorem collect_fiber (r : ι → X) (u : List ι) (x : X)
    {order : List X} (hn : order.Nodup) :
    fiber r (order.flatMap (fiber r u)) x = if x ∈ order then fiber r u x else [] := by
  induction order with
  | nil => simp [fiber]
  | cons y l ih =>
    obtain ⟨hy,hl⟩ := List.nodup_cons.mp hn
    have hadd : fiber r ((y :: l).flatMap (fiber r u)) x =
        fiber r (fiber r u y) x ++ fiber r (l.flatMap (fiber r u)) x := by
      simp only [fiber,List.flatMap_cons,List.filter_append]
    rw [hadd,ih hl]
    by_cases he : y = x
    · subst y
      simp [fiber,hy,List.filter_filter]
    · have hz : fiber r (fiber r u y) x = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro i hi
        have hy' := beq_iff_eq.mp (List.mem_filter.mp hi).2
        simp [hy',he]
      rw [hz,List.nil_append]
      simp [Ne.symm he]

theorem collect (r : ι → X) (u : List ι) {order : List X}
    (hn : order.Nodup) (hall : ∀ x, x ∈ order) :
    Within r u (order.flatMap (fiber r u)) := by
  intro x
  exact ((collect_fiber r u x hn).trans (ite_eq_left (hall x))).symm

theorem permuted_tiles {n : ℕ} (r : ι → X) (u : List ι) (e : Fin n ≃ X)
    (π : PermutationClock.Order n) :
    Within r u (PermutationClock.tiles (fiber r u ∘ e) π).flatten := by
  let order := List.ofFn fun i ↦ e (π i)
  have hn : order.Nodup := List.nodup_ofFn.mpr (e.injective.comp π.injective)
  have hall (x : X) : x ∈ order := List.mem_ofFn.mpr
    ⟨π.symm (e.symm x),by simp⟩
  have ht : PermutationClock.tiles (fiber r u ∘ e) π = order.map (fiber r u) := by
    simp only [PermutationClock.tiles,order,List.map_ofFn,Function.comp_def]
  rw [ht,← List.flatMap_def]
  exact collect r u hn hall

end SFM.PriceTransport.Path

namespace SFM.BaseField.Slots.RunTiles
open Finset Interleave PriceTransport SFM.PriceTransport.Path

variable {ι J : Type*} {B X : Type} [DecidableEq X] {L R : List ι}
    {s : ι → B} {σ : B → J} (T : RunTiles L R s σ X)

theorem within_interleaving {v : List ι} (p : ι → Bool)
    (hl : v.filter p = L) (hr : v.filter (fun x ↦ !p x) = R) :
    Within T.r (L ++ R) v := by
  intro t
  rw [List.filter_append]
  by_cases ht : t ∈ T.side
  · have hz : R.filter (fun x ↦ T.r x == t) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro x hx
      exact fun h ↦ T.right x hx ((beq_iff_eq.mp h).symm ▸ ht)
    rw [hz,List.append_nil,← congrArg (List.filter (fun i ↦ T.r i == t)) hl,List.filter_filter]
    apply List.filter_congr
    intro i hi
    cases hp : p i with
    | true => simp
    | false =>
      have hi' : i ∈ R := by rw [← hr]; simp [hi,hp]
      have he : T.r i ≠ t := by intro h; exact T.right _ hi' (h.symm ▸ ht)
      simp [he]
  · have hz : L.filter (fun x ↦ T.r x == t) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro x hx
      exact fun h ↦ ht (beq_iff_eq.mp h ▸ T.left x hx)
    rw [hz,List.nil_append,← congrArg (List.filter (fun i ↦ T.r i == t)) hr,List.filter_filter]
    apply List.filter_congr
    intro i hi
    cases hp : p i with
    | false => simp
    | true =>
      have hi' : i ∈ L := by rw [← hl]; simp [hi,hp]
      have he : T.r i ≠ t := by intro h; exact ht (h ▸ T.left _ hi')
      simp [he]

theorem within_swap : Within T.r (L ++ R) (R ++ L) := by
  apply T.within_interleaving (fun x ↦ decide (T.r x ∈ T.side))
  · rw [List.filter_append,List.filter_eq_nil_iff.mpr,List.filter_eq_self.mpr,List.nil_append]
    · exact fun x hx ↦ by simp [T.left _ hx]
    · exact fun x hx ↦ by simp [T.right _ hx]
  · rw [List.filter_append,List.filter_eq_self.mpr,List.filter_eq_nil_iff.mpr,List.append_nil]
    · exact fun x hx ↦ by simp [T.left _ hx]
    · exact fun x hx ↦ by simp [T.right _ hx]

variable {α : Type*} [DecidableEq α] [Fintype X] [Fintype B] [DecidableEq B]
    {Z : Type} [Fintype Z] {N : ℕ} {a b u h : ℝ} {q : B → ℝ} {z : Z → B → ℝ}
    {f : Finset α → ℝ} {D : B → B → ℝ} {D' : X → X → ℝ} {C : ℝ} {i : B}

/-- Collection is a comparison with an empty second run. -/
theorem collection_diameter (U : RunTiles L [] s (signature N b u q z) X)
    (A : ι → Finset α) (t : Tracks N a b u q z) (hh : 0 ≤ h)
    (hf : IsSubmodular f) (P : Finset α)
    (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (hn : L.Nodup)
    (hl : ∀ x ∈ L, tally N b u q z (s x) = tally N b u q z i)
    (F G : Finset B) (hC : 1 ≤ C) (hD : ∀ i j, ∃ w, D i j ≤ C * |z w i - z w j|)
    (hd : ∀ i j, 0 ≤ D' i j) (hself : ∀ i, D' i i = 0)
    (hcost : ∀ i j, i ≠ j → D' i j ≤ D (U.rep i) (U.rep j) + 2 * C * u) :
    PriceTransport.diameter D' (quotient A P L U.r f) ≤ pairFactor Z C *
      scanWeighted A s f P N b u h q z F G L := by
  have hd' := U.local_diameter A t hh hf P ha (by simpa using hn) hl
    (j := i) (by simp) F G hC hD hd hself hcost
  simpa [cover] using hd'

end SFM.BaseField.Slots.RunTiles
end

