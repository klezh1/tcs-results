module
public import SFM.FilterPilotRegion
public import SFM.BaseFieldTieInstall
public import SFM.BaseFieldSupport
public import SFM.CompetitorLift

/-!
# The physical scan of an enlarged window

The atom names remain the original ones. The local score labels are
the subtype inside the enlargement. The arbitrary extension of the
label map is never used on the actual scan.
-/

@[expose] public section
namespace SFM.FilterPilot
open Finset BaseField BaseField.Windows Widths Folds SignBase
open PriceTransport PriceTransport.Pass Interleave
noncomputable section

variable {α ι σ : Type} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
    {h : ℝ} {j : ℤ} {q : ι → ℝ}
    (D : Slab.Layout α ι σ)

def block (h : ℝ) (j : ℤ) := D.order.filter fun i => decide (inside h j (D.q i))
def prior (h : ℝ) (j : ℤ) := (preceding h j D.q).biUnion D.A

omit [Fintype ι] [DecidableEq ι] in
def assign (x : Region h j q) (i : ι) : Region h j q :=
  if hi : inside h j (q i) then ⟨i,hi⟩ else x

theorem mem_block (i : ι) : i ∈ block D h j ↔ inside h j (D.q i) := by
  have hi : i ∈ D.order := List.mem_toFinset.mp (D.all.symm ▸ mem_univ i)
  simp [block,hi]

variable (x : Region h j D.q)

theorem assign_val {i : ι} (hi : i ∈ block D h j) : (assign x i).val = i := by
  rw [assign,dite_eq_left ((mem_block D _).mp hi)]

theorem represented (y : Region h j D.q) : ∃ i ∈ block D h j, assign x i = y := by
  have hi := (mem_block D y.val).mpr y.property
  exact ⟨_,hi,Subtype.ext (assign_val D x hi)⟩

theorem all_sep : Disjoint (prior D h j) (cover D.A (block D h j)) := by
  apply disjoint_left.mpr
  intro a ha hb
  obtain ⟨i,hi,ha⟩ := mem_biUnion.mp ha
  obtain ⟨k,hk,hb⟩ := (Slab.mem_cover_iff _ _ _).mp hb
  have he : i ≠ k := by
    rintro rfl
    exact ((mem_block D _).mp hk).2.not_ge ((mem_upperSet _ _ _).mp hi)
  exact disjoint_left.mp ((Competitor.partition_of_perm D (.refl _)).separate _ _ he) ha hb

theorem block_length : (block D h j).length ≤ Fintype.card ι := by
  have he : D.order.length = Fintype.card ι := by
    rw [← List.toFinset_card_of_nodup D.nodup,D.all,card_univ]
  exact (List.length_filter_le _ _).trans_eq he

theorem block_ordered :
    (block D h j).Pairwise fun i k => (D.q ∘ labels h j D.q) (assign x k) ≤
      (D.q ∘ labels h j D.q) (assign x i) := by
  suffices ∀ l : List ι, l.Pairwise (fun i k => D.q k ≤ D.q i) →
      (∀ i ∈ l, (assign x i).val = i) →
      l.Pairwise (fun i k => D.q (assign x k).val ≤ D.q (assign x i).val) from
    this _ (D.sorted.filter _) (fun _ hi => assign_val D x hi)
  intro l
  induction l with
  | nil => exact fun _ _ => .nil
  | cons i l ih =>
    intro hs hu
    obtain ⟨hi,hs⟩ := List.pairwise_cons.mp hs
    exact List.pairwise_cons.mpr ⟨fun k hk => by
      rw [hu i (by simp),hu k (List.mem_cons_of_mem _ hk)];exact hi k hk,
      ih hs (fun k hk => hu k (List.mem_cons_of_mem _ hk))⟩

theorem expand_eq (S : Finset (Region h j D.q)) :
    expand D.A (block D h j) (assign x) S = (S.map (labels h j D.q)).biUnion D.A := by
  ext a
  rw [expand_mem,mem_biUnion]
  constructor
  · rintro ⟨i,hi,hs,ha⟩
    exact ⟨i,mem_map.mpr ⟨_,hs,assign_val D x hi⟩,ha⟩
  · rintro ⟨i,hi,ha⟩
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hi
    have hb := (mem_block D y.val).mpr y.property
    have he : assign x y.val = y := Subtype.ext (assign_val D x hb)
    exact ⟨_,hb,he.symm ▸ hy,ha⟩

theorem quotient_eq (f : Finset α → ℝ) :
    quotient D.A (prior D h j) (block D h j) (assign x) f =
      localTable h j D.q (Competitor.table D.A f) := by
  ext S
  rw [quotient,expand_eq,localTable,minor,Competitor.table,Competitor.table,union_biUnion]
  rfl

def price (f : Finset α → ℝ) :=
  coordinate D.A (prior D h j) (assign x) f (block D h j)

theorem price_base {f : Finset α → ℝ} (hf : IsSubmodular f) :
    IsBase (localTable h j D.q (Competitor.table D.A f)) (price D x f) := by
  rw [← quotient_eq D x]
  exact Slots.scan_base D.A (assign x) hf _ (D.disjoint.filter _)

theorem price_attains (f : Finset α → ℝ) :
    lovasz (localTable h j D.q (Competitor.table D.A f)) (D.q ∘ labels h j D.q) =
      ∑ i, (D.q ∘ labels h j D.q) i * price D x f i := by
  rw [← quotient_eq D x]
  exact scan_support D.A (assign x) f _ (block_ordered D x)

end
end SFM.FilterPilot
