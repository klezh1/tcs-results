module

public import SFM.BaseFieldFactory

/-!
# One comparison on all individual labels of a tie

The label set is the set of representatives active in the whole window,
so the same rational aspect and separation estimates apply to every tie.
-/

@[expose] public section
namespace SFM.BaseField.Scene
open Finset Interleave PriceTransport
noncomputable section

variable {α ι B Z : Type} [DecidableEq α] [Fintype B] [DecidableEq B] [Fintype Z]
    {R : Scene α ι B Z} {P : Finset α} {l m : List ι}

structure Stock (R : Scene α ι B Z) : Prop where
  size : Fintype.card B ≤ R.n
  separated : ∀ i j, i ≠ j → R.d ≤ R.D i j

theorem Segment.stock (h : R.Segment P l) (hs : ∀ b, ∃ x ∈ l, R.label x = b) :
    R.Stock := by
  classical
  constructor
  · have he : l.toFinset.image R.label = univ := by
      apply eq_univ_of_forall
      intro i
      obtain ⟨x,hx,hxi⟩ := hs i
      exact mem_image.mpr ⟨x,List.mem_toFinset.mpr hx,hxi⟩
    rw [← card_univ,← he]
    exact card_image_le.trans ((List.toFinset_card_le _).trans h.size)
  · intro i j hij
    obtain ⟨x,hx,rfl⟩ := hs i
    obtain ⟨y,hy,rfl⟩ := hs j
    exact h.separate x hx y hy (fun he => hij (congrArg R.label he))

theorem Segment.within (h : R.Segment P l) (hp : l.Perm m) :
    Path.Within R.label l m := by
  intro b
  refine (hp.filter _).eq_of_pairwise (le := fun _ _ => True) ?_
    (List.pairwise_of_forall fun _ _ => trivial) (List.pairwise_of_forall fun _ _ => trivial)
  intro x y hx hy _ _
  obtain ⟨hx,h₁⟩ := List.mem_filter.mp hx
  obtain ⟨hy,h₂⟩ := List.mem_filter.mp hy
  by_contra hne
  have hr := h.separate x hx y (hp.mem_iff.mpr hy) hne
  have he := (beq_iff_eq.mp h₁).trans (beq_iff_eq.mp h₂).symm
  rw [cost,he,R.metric.self] at hr
  exact R.floor.not_ge hr

theorem install_individual (h : R.Segment P l) (hs : R.Stock) (hn : l ≠ [])
    (hp : l.Perm m) :
    ∃ I : Instruction α ι, R.Ready [I] ∧ Ledger R.atom P l m [I] ∧
      ∀ f : Finset α → ℝ, I.target R.atom f ≤
        8 * (R.K : ℝ) * diameter R.D (quotient R.atom P l R.label f) := by
  obtain ⟨x,_⟩ := List.exists_mem_of_ne_nil _ hn
  have hg : Anchor.Geometry univ R.D :=
    ⟨⟨R.label x,mem_univ _⟩,fun i _ => R.metric.self i,
      fun i _ j _ => R.metric.symm i j,fun i _ j _ k _ => R.metric.triangle i j k⟩
  have hh : R.d/2 ≤ (R.n:ℝ) := (le_max_right _ _).trans R.upper
  have he : 2 * (R.d / 2) = R.d := by ring
  obtain ⟨g,hz,hr,hf⟩ := stock_floor_board R.label hg R.size R.lower hh R.levels R.tie_aspect
    (by rw [he]; exact hs.separated)
  let I : Instruction α ι :=
    { pre := P
      old := l
      newOrder := m
      X := B
      tile := R.label
      distance := R.D
      geometry := hg
      depth := R.depth
      board := g
      rational := hr
      stable := h.within hp }
  have hk : I.passes ≤ R.K := R.passes_le hs.size
  refine ⟨I,?_,Ledger.one I rfl,?_⟩
  · have hv : I.Valid R.atom R.cost R.d := by
      refine ⟨h.nodup,h.before,fun t ht => ⟨?_,?_⟩⟩
      · intro n hn i _ j _ hv
        exact g.fits R.label t (g.range_of_mem _ ht) n hn i j hv
      · exact fun j hj => he.ge.trans (hf t j hj)
    have hj : I.Capped R.n := ⟨R.depth_le,hz⟩
    constructor
    · intro J hJ
      rw [List.mem_singleton.mp hJ]
      exact ⟨hv,hk⟩
    · intro J hJ
      rw [List.mem_singleton.mp hJ]
      exact ⟨hj,hs.size⟩
  · intro f
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr hk) (by norm_num)) (diameter_nonneg _ _ R.metric.nonneg)

end
end SFM.BaseField.Scene
