module

public import SFM.PriceTransportAdjustment
public import SFM.FiniteMenuPaid

/-!
# A finite stock of physical adjustment draws

The index of a cut is only its ordinal in a list of bounded length.
A cut consists of a grid, a mask, a direction, and two numbers from
fixed rational catalogues. This construction does not enumerate real
phases, or choose a representative separately for each input table.
-/

@[expose] public section
namespace SFM.PriceTransport.Adjustment
open Finset MeasuredSample InternalPrice.PilotRoute FiniteMenu
open scoped Classical
noncomputable section

variable {X : Type}

def words (U : Finset X) (K : ℕ) :=
  (range (K+1)).biUnion fun n => univ.image fun f : Fin n → ↥U =>
    List.ofFn (fun i => (f i).val)

theorem word_mem {U : Finset X} {K : ℕ} {l : List X}
    (hl : l.length ≤ K) (hu : ∀ x ∈ l, x ∈ U) : l ∈ words U K := by
  refine mem_biUnion.mpr ⟨l.length,mem_range.mpr (Nat.lt_succ_of_le hl),?_⟩
  exact mem_image.mpr ⟨fun i => ⟨l.get i,hu _ (l.get_mem i)⟩,mem_univ _,List.ofFn_get l⟩

theorem part_le {l : List (List X)} {w : List X} (hw : w ∈ l) :
    w.length ≤ l.flatten.length := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    rw [List.flatten_cons,List.length_append]
    rcases List.mem_cons.mp hw with h | h
    · rw [h]; exact Nat.le_add_right _ _
    · exact (ih h).trans (Nat.le_add_left _ _)

variable (α β ι : Type) [Fintype α] [Fintype β] [Fintype ι]
    [DecidableEq α] [DecidableEq β] [DecidableEq ι] (K : ℕ) (T : Finset ℚ)

def partitions := words (words (univ : Finset ι) (Fintype.card ι)) (2^K)

def entries : Finset (Entry α ι) :=
  univ.image fun z :
      Finset α × ↥(partitions ι K) × (ι → Bool) × Bool × ↥T × ↥T =>
        ⟨⟨z.1,z.2.1.val,z.2.2.1,z.2.2.2.1⟩, z.2.2.2.2.1.val, z.2.2.2.2.2.val⟩

def stock : Finset (PairDraw (Table β) (Option ι)) :=
  (range (K+1)).biUnion fun k =>
    univ.image fun z :
        (ι → Finset α) × (Finset α → Finset β) × (Fin k → ↥(entries α ι K T)) =>
      draw z.1 z.2.1 (fun j => (z.2.2 j).val)

variable {α β ι K T} {J : Type} [Fintype J] {r : J → Entry α ι}

omit [DecidableEq α] in
theorem entry_mem {e : Entry α ι} (h : Legal e) (hp : e.cut.parts.length ≤ 2^K)
    (hu : Listed T e.weight) (hv : Listed T e.radius) : e ∈ entries α ι K T := by
  have hw : e.cut.parts ∈ partitions ι K := word_mem hp fun _ hx =>
    word_mem ((part_le hx).trans h.valid.length_le_card) (fun _ _ => mem_univ _)
  obtain ⟨u,hu,he⟩ := hu
  obtain ⟨v,hv,hf⟩ := hv
  exact mem_image.mpr ⟨(e.cut.pre,⟨_,hw⟩,e.cut.mask,e.cut.forward,⟨u,hu⟩,⟨v,hv⟩),
    mem_univ _,by dsimp only; rw [he,hf]⟩

def ordinal (r : J → Entry α ι) (j : Fin (Fintype.card J)) :=
  r ((Fintype.equivFin J).symm j)

omit [DecidableEq β] in
theorem stock_mem (A : ι → Finset α) (φ : Finset α → Finset β)
    (hj : Fintype.card J ≤ K) (hr : ∀ j, r j ∈ entries α ι K T) :
    draw A φ (ordinal r) ∈ stock α β ι K T := by
  refine mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le hj),?_⟩
  exact mem_image.mpr ⟨(A,φ,fun j => ⟨ordinal r j,hr _⟩),mem_univ _,rfl⟩

omit [Fintype ι] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [DecidableEq ι] in
private theorem split_length (ws : List (List ι)) (m : ι → Bool) :
    (Pass.split ws m).length = ws.length * 2 := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    unfold Pass.split at *
    rw [List.flatMap_cons,List.length_append,List.length_cons,ih]
    simp [Nat.add_mul,add_comm]

omit [Fintype ι] [DecidableEq ι] in
theorem stage_length (u : List ι) (m : ℕ → ι → Bool) (n : ℕ) :
    (Path.state m u n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Path.state,split_length,ih,pow_succ]

end
end SFM.PriceTransport.Adjustment
