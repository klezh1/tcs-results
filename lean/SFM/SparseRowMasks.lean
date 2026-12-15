module
public import SFM.SparseSceneList

/-!
# Which masks the physical pilot receives

Put the negative exclusive shore first. The intersection is
unchanged, and both exclusive lists lift without any extra labels.
-/

@[expose] public section
namespace SFM.Sparse.Parity.Plan
open Finset BaseField BaseField.Slots Folds Widths
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {K m k : ℕ} {q : ι → ℝ} {R : ℕ → ℝ} {h : ℕ → ℕ}
  {D : Finset ι} {φ : ℕ → ι → ℝ} {ζ δ : ℝ}
  (P : Plan q φ K m h R ζ D δ k) (i : Families K) (w : Rows m)
  {f : Finset ι → ℝ} {g : Region (R i.1) i.2 w q → ℝ}
  (x : P.Ticket i w)

def negativeMask :=
  let e := labels (R i.1) i.2 w q
  above ((q ∘ e) - (φ i.1 ∘ e)) ((P.strips i w).get x).1

def positiveMask :=
  let e := labels (R i.1) i.2 w q
  upperSet ((q ∘ e) + (φ i.1 ∘ e)) ((P.strips i w).get x).2

theorem gap_local (f : Finset ι → ℝ) :
    gap (restricted (R i.1) i.2 w q f) (P.negativeMask i w x) (P.positiveMask i w x) =
      P.mass i w f x := by
  rw [← P.local_mass i w f x]
  unfold Folds.measured negativeMask positiveMask gap
  dsimp only
  rw [add_comm,inter_comm,union_comm]

theorem pair_le (hg : IsBase (restricted (R i.1) i.2 w q f) g) :
    pairEnergy (restricted (R i.1) i.2 w q f) g (P.negativeMask i w x)
      (P.positiveMask i w x) ≤ 2 * P.residuals i w f g x := by
  have hv := residual_nonneg hg (P.positiveMask i w x)
  change 2 * _ + _ ≤ 2 * (Widths.residual _ _ (P.positiveMask i w x) +
    Widths.residual _ _ (P.negativeMask i w x))
  linarith only [hv]

theorem lift_masks :
    let e := labels (R i.1) i.2 w q
    let b := before (R i.1) i.2 w q
    let t := (P.strips i w).get x
    b ∪ (P.positiveMask i w x).map e = upperSet (q + φ i.1) t.2 ∧
    b ∪ (P.negativeMask i w x).map e = above (q - φ i.1) t.1 := by
  obtain ⟨ha,hb,_⟩ := window_strip (P.valid i w) (List.get_mem _ x)
  exact masks_local (P.deck.bands _ i.1.isLt).bound ha (sub_pos.mp (P.size_pos i w x)) hb

theorem lift_common :
    let e := labels (R i.1) i.2 w q
    let b := before (R i.1) i.2 w q
    let t := (P.strips i w).get x
    b ∪ (P.negativeMask i w x ∩ P.positiveMask i w x).map e = common q (φ i.1) t.1 t.2 := by
  obtain ⟨hp,hn⟩ := P.lift_masks i w x
  dsimp only [common]
  rw [inter_comm,map_inter,union_inter_distrib_left,hp,hn]

omit [DecidableEq ι] in
theorem row_disjoint (S : Finset (Region (R i.1) i.2 w q)) :
    Disjoint (before (R i.1) i.2 w q) (S.map (labels (R i.1) i.2 w q)) := by
  apply disjoint_left.mpr
  intro b hb h
  obtain ⟨l,_,rfl⟩ := mem_map.mp h
  exact l.property.2.not_ge ((mem_upperSet _ _ _).mp hb)

omit [Fintype ι] in
theorem exclusive {b F G : Finset ι} (h : Disjoint b F) : F \ G = (b ∪ F) \ (b ∪ G) := by
  ext t
  simp only [mem_sdiff,mem_union]
  constructor
  · exact fun ⟨hf,hg⟩ => ⟨.inr hf,fun h' => h'.elim
      (fun hb => disjoint_left.mp h hb hf) hg⟩
  · exact fun ⟨hf,hg⟩ => ⟨hf.resolve_left (fun hb => hg (.inl hb)),fun h' => hg (.inr h')⟩

theorem lift_exclusive :
    let e := labels (R i.1) i.2 w q
    let t := (P.strips i w).get x
    (P.negativeMask i w x \ P.positiveMask i w x).map e = Strip.left q (φ i.1) t.1 t.2 ∧
    (P.positiveMask i w x \ P.negativeMask i w x).map e = Strip.right q (φ i.1) t.1 t.2 := by
  obtain ⟨hp,hn⟩ := P.lift_masks i w x
  dsimp only [Strip.left,Strip.right]
  constructor <;> rw [map_sdiff,exclusive (row_disjoint i w _),hp,hn]

end
end SFM.Sparse.Parity.Plan
