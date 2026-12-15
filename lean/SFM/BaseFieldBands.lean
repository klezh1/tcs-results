module

public import SFM.BaseFieldTree
public import SFM.BaseFieldTerminal
public import SFM.Folds

/-!
# The two adjacent sides of a sorted window

The four bands of a decreasing priority list are the common prefix,
the first side, the second side and the exterior. The two moving sides
split into nonempty runs indexed by their actual key counts.
-/

@[expose] public section
namespace SFM.BaseField
open Finset Interleave PriceTransport Slots Runs
noncomputable section

variable {α ι B Z : Type} [DecidableEq α] [Fintype B] [DecidableEq B] [Fintype Z]
    {R : Scene α ι B Z} {P : Finset α} {l m : List ι} {f : Finset α → ℝ}

theorem Runs.four (c : ι → ℕ) (hc : ∀ x, c x ≤ 3)
    (h : l.Pairwise fun i j => c j ≤ c i) :
    l = group c 3 l ++ (group c 2 l ++ group c 1 l) ++ group c 0 l := by
  induction l with
  | nil => simp [group]
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := List.pairwise_cons.mp h
    have he (a : ℕ) (ha : c x < a) : group c a l = [] :=
      List.filter_eq_nil_iff.mpr (fun i hi => by simp [(hx i hi).trans_lt ha |>.ne])
    have hg (a : ℕ) : group c a (x::l) =
        if c x = a then x :: group c a l else group c a l := by
      simp only [group,List.filter_cons,decide_eq_true_eq]
    rw [hg,hg,hg,hg]
    have ht := ih hl
    have hs := hc x
    have h' : c x = 0 ∨ c x = 1 ∨ c x = 2 ∨ c x = 3 := by omega
    rcases h' with h'|h'|h'|h'
    · simp only [he 3 (by omega),he 2 (by omega),he 1 (by omega),List.nil_append] at ht
      simp [h',he 3 (by omega),he 2 (by omega),he 1 (by omega),← ht]
    · simp only [he 3 (by omega),he 2 (by omega),List.nil_append] at ht
      simpa [h',he 3 (by omega),he 2 (by omega)] using congrArg (List.cons x) ht
    · simp only [he 3 (by omega),List.nil_append] at ht
      simpa [h',he 3 (by omega)] using congrArg (List.cons x) ht
    · simpa [h'] using congrArg (List.cons x) ht

namespace Scene

def band (R : Scene α ι B Z) (l : List ι) (c : ℕ) :=
  group (category R.F R.G ∘ R.label) c (R.sorted l)

theorem bands (R : Scene α ι B Z) (l : List ι) :
    R.sorted l = R.band l 3 ++ (R.band l 2 ++ R.band l 1) ++ R.band l 0 := by
  refine Runs.four _ (fun i => category_bound _ _ _) ((R.sorted_order l).imp ?_)
  intro i j h
  rcases h.eq_or_lt with h|h
  · exact (key_eq.mp h).1.le
  rcases key_lt.mp h with hi|⟨hi,_⟩
  · exact hi.le
  · exact hi.le

theorem band_mem (R : Scene α ι B Z) (l : List ι) (c : ℕ) (i : ι) :
    i ∈ R.band l c ↔ i ∈ l ∧ category R.F R.G (R.label i) = c := by
  rw [band,mem_group,← (R.sorted_perm l).mem_iff]
  rfl

theorem band_left (R : Scene α ι B Z) (l : List ι) (i : ι) :
    i ∈ R.band l 2 ↔ i ∈ l ∧ R.label i ∈ R.F \ R.G := by
  rw [R.band_mem,category,mem_sdiff]
  split_ifs <;> simp_all

theorem band_right (R : Scene α ι B Z) (l : List ι) (i : ι) :
    i ∈ R.band l 1 ↔ i ∈ l ∧ R.label i ∈ R.G \ R.F := by
  rw [R.band_mem,category,mem_sdiff]
  split_ifs <;> simp_all

theorem band_both (R : Scene α ι B Z) (l : List ι) (i : ι) :
    i ∈ R.band l 3 ↔ i ∈ l ∧ R.label i ∈ R.F ∩ R.G := by
  rw [R.band_mem,category,mem_inter]
  split_ifs <;> simp_all

theorem ordered_band (R : Scene α ι B Z) (l : List ι) (c : ℕ) :
    (R.band l c).Pairwise fun i j => R.key j ≤ R.key i :=
  (R.sorted_order l).filter _

structure Bands (R : Scene α ι B Z) (l : List ι) where
  n : ℕ
  m : ℕ
  left : Fin n → List ι
  right : Fin m → List ι
  first : rows left = R.band l 2
  second : rows right = R.band l 1
  lkeys : ∀ i, R.Uniform (left i)
  rkeys : ∀ j, R.Uniform (right j)
  lcount : n ≤ R.keys.length
  rcount : m ≤ R.keys.length

theorem cut_band (R : Scene α ι B Z) (l : List ι) (c : ℕ) :
    ∃ (n : ℕ) (L : Fin n → List ι), rows L = R.band l c ∧
      (∀ i, R.Uniform (L i)) ∧ n ≤ R.keys.length := by
  obtain ⟨r,hr,hn,hc⟩ := chunks R.key (R.ordered_band l c)
  refine ⟨r.length,r.get,by rw [rows,List.ofFn_get,hr],
    fun i => hc _ (List.get_mem _ i),?_⟩
  have hs : occupied R.key (R.band l c) ⊆
      univ.image (Slots.key R.N R.b R.u R.q R.z R.F R.G) := by
    intro k hk
    obtain ⟨i,_,rfl⟩ := (mem_occupied _).mp hk
    exact mem_image_of_mem _ (mem_univ _)
  rw [hn,keys,Slots.keys,length_sort]
  exact card_le_card hs

theorem split_exists (R : Scene α ι B Z) (l : List ι) : Nonempty (R.Bands l) := by
  obtain ⟨n,L,hl,hL,hn⟩ := R.cut_band l 2
  obtain ⟨m,U,hu,hU,hm⟩ := R.cut_band l 1
  exact ⟨⟨n,m,L,U,hl,hu,hL,hU,hn,hm⟩⟩

namespace Bands
variable (B' : R.Bands l)

def middle := rows B'.left ++ rows B'.right
def start (R : Scene α ι B Z) (l : List ι) (P : Finset α) := P ∪ cover R.atom (R.band l 3)

theorem split : R.sorted l = R.band l 3 ++ B'.middle ++ R.band l 0 := by
  rw [middle,B'.first,B'.second]
  exact R.bands l

theorem segment (h : R.Segment P l) : R.Segment (start R l P) B'.middle := by
  have hp := h.perm (R.sorted_perm l)
  rw [B'.split] at hp
  exact hp.middle

end Bands
end Scene
end
end SFM.BaseField
