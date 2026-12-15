module
public import SFM.EpochCountsMarking

/-!
# Computing marks on a local row space

The public state stores four lists of chosen pairs, one for each test.
At every visit a maximal extension covers each violation of that test.
The union with the old marks, large supports and current zero classes
is the new marked set, excluding the two fixed bits themselves.
-/

@[expose] public section
namespace SFM.EpochCounts.Marking
open Finset Movement Resample Information Ticks Ticks.History Budget CenterUpdate
open scoped Classical
noncomputable section

variable {Ω L α : Type*} [Fintype Ω] {s : Scale} {X : L → Ω → Bool}
   {μ ν : Law Ω} {G : Ω → Prop} {B : Names α L}

structure Sheet (L : Type*) where
  pairs : Test → Finset (MatchedPair L)
  valid : ∀ m, Selection.Compatible (pairs m)

namespace Sheet

def start : Sheet L := ⟨fun _ => ∅,by simp [Selection.Compatible]⟩

def update (Q : Sheet L) (s : Scale) (z : Bool → L) (A : Launch L) (y : Reading L)
    (t : ℕ) : Sheet L where
  pairs m := Selection.extend (Q.pairs m) (batch s z A y t m)
  valid m := (Selection.possible _ _).choose_spec.2.2.1 (Q.valid m)

theorem touched (Q : Sheet L) (s : Scale) (z : Bool → L) (A : Launch L) (y : Reading L)
    (t : ℕ) {i j : L} {m : Test} (hi : m.allowed A.active i j) (hf : m.fails s z A.first y i j) :
    ∃ p ∈ (Q.update s z A y t).pairs m, p.endpoint i ∨ p.endpoint j := by
  let q : MatchedPair L := ⟨i,j,A.time,t⟩
  have hq : q ∈ batch s z A y t m :=
    mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr (endpoints hi),hi,hf⟩,rfl⟩
  obtain ⟨p,hp,_,x,hx,hy⟩ := (Selection.possible (Q.pairs m) _).choose_spec.2.2.2
    (Q.valid m) q hq
  refine ⟨p,hp,?_⟩
  change x = i ∨ x = j at hx
  rcases hx with rfl|rfl
  · exact Or.inl hy
  · exact Or.inr hy

end Sheet

structure Host (s : Scale) (B : Names α L) (X : L → Ω → Bool) (μ ν : Law Ω)
    (G : Ω → Prop) where
  birth : ℕ
  time : ℕ
  sheet : Sheet L
  mass : 1/2 ≤ prob ν.p G
  low : ∀ x, X (B.label B.lo) x = false
  high : ∀ x, X (B.label B.hi) x = true
  floor : B.separated X μ s
  reject : 1 - prob ν.p G ≤ s.p (-31360000)

namespace Host
variable (P : Host s B X μ ν G)

def update := P.sheet.update s (fun b => B.label (if b then B.hi else B.lo))
  (B.launch P.birth (Readout.raw X μ.p)) (reading X ν.p G) P.time

def row := B.visit X ν G P.mass

def chosen (i : α) := ∃ m, ∃ p ∈ P.update.pairs m, p.endpoint (B.label i)

def zero (i : α) := ∃ j, i ≠ j ∧ P.row.raw i j = 0

variable [Fintype α] (old big : Finset α)

def labels := univ.filter fun i => i ≠ B.lo ∧ i ≠ B.hi ∧
  (i ∈ old ∨ i ∈ big ∨ P.chosen i ∨ P.zero i)

theorem mem {i : α} :
    i ∈ P.labels old big ↔ i ≠ B.lo ∧ i ≠ B.hi ∧
      (i ∈ old ∨ i ∈ big ∨ P.chosen i ∨ P.zero i) :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩

theorem lo : B.lo ∉ P.labels old big := fun h => ((P.mem old big).mp h).1 rfl
theorem hi : B.hi ∉ P.labels old big := fun h => ((P.mem old big).mp h).2.1 rfl

theorem includes (hl : B.lo ∉ big) (hh : B.hi ∉ big) : big ⊆ P.labels old big := by
  intro i h
  exact (P.mem old big).mpr ⟨fun he => hl (he ▸ h),fun he => hh (he ▸ h),
    .inr (.inl h)⟩

theorem persists (hl : B.lo ∉ old) (hh : B.hi ∉ old) : old ⊆ P.labels old big := by
  intro i h
  exact (P.mem old big).mpr ⟨fun he => hl (he ▸ h),fun he => hh (he ▸ h),.inl h⟩

theorem single (i : α) (h : i ∉ P.labels old big) (hl : i ≠ B.lo) (hh : i ≠ B.hi)
    (j : α) (hz : P.row.raw i j = 0) : j = i :=
  by_contra fun hn => h ((P.mem old big).mpr
    ⟨hl,hh,.inr (.inr (.inr ⟨j,Ne.symm hn,hz⟩))⟩)

theorem clear {i j : α} {m : Test}
    (hi : i ∉ P.labels old big) (hj : j ∉ P.labels old big)
    (hi₀ : i ≠ B.lo) (hi₁ : i ≠ B.hi) (hj₀ : j ≠ B.lo) (hj₁ : j ≠ B.hi)
    (ha : m.allowed (B.free.map B.label) (B.label i) (B.label j)) :
    ¬m.fails s (fun b => B.label (if b then B.hi else B.lo))
      (Readout.raw X μ.p) (reading X ν.p G) (B.label i) (B.label j) := by
  intro hf
  obtain ⟨p,hp,h|h⟩ := P.sheet.touched s _ (B.launch P.birth (Readout.raw X μ.p))
    _ P.time ha hf
  · exact hi ((P.mem old big).mpr ⟨hi₀,hi₁,.inr (.inr (.inl ⟨m,p,hp,h⟩))⟩)
  · exact hj ((P.mem old big).mpr ⟨hj₀,hj₁,.inr (.inr (.inl ⟨m,p,hp,h⟩))⟩)

omit [Fintype α] in
theorem present {i : α} (hl : i ≠ B.lo) (hh : i ≠ B.hi) :
    B.label i ∈ B.free.map B.label := mem_map.mpr ⟨i,B.included i hl hh,rfl⟩

theorem fixed {i : α} (hi : i ∉ P.labels old big) (hi₀ : i ≠ B.lo) (hi₁ : i ≠ B.hi)
    (b : Bool) :
    P.row.lost i (if b then B.hi else B.lo) ≤
      s.p (-960000) * (B.first X μ).d i (if b then B.hi else B.lo) := by
  apply le_of_not_gt
  intro h
  have hn : i ≠ (if b then B.hi else B.lo) := by split <;> assumption
  exact P.clear old big (m := .missing (some b)) hi hi hi₀ hi₁ hi₀ hi₁
    ⟨present hi₀ hi₁,rfl⟩ ⟨P.floor _ _ hn,h⟩

omit [Fintype α] in
theorem loss_symm (i j : α) : P.row.lost i j = P.row.lost j i := by
  rw [Visit.lost,Visit.lost,P.row.d_pseudo.symm]
  exact congrArg (_ - ·) ((P.row.gaps_pseudo G).symm i j)

theorem lost (i : α) (hi : i ∉ P.labels old big) (j : α) (hj : j ∉ P.labels old big) :
    P.row.lost i j ≤ s.p (-960000) * (B.first X μ).d i j := by
  by_cases he : i = j
  · rw [he,Visit.lost,P.row.d_pseudo.self,(B.first X μ).d_pseudo.self,mul_zero,zero_sub]
    exact neg_nonpos.mpr (gap_nonneg _ _ _ ν.nonneg)
  by_cases h₁ : i = B.lo ∨ i = B.hi
  · by_cases h₂ : j = B.lo ∨ j = B.hi
    · have hx : (B.first X μ).Ends B.lo B.hi := ⟨P.low,P.high⟩
      have hh : (B.first X μ).d i j = 1 := by
        rcases h₁ with h|h <;> rcases h₂ with h'|h'
        · exact (he (h.trans h'.symm)).elim
        · rw [h,h',(hx.ordinary_edges _).2,hx.ordinary.1,sub_zero]
        · rw [h,h',(hx.ordinary_edges _).1,hx.ordinary.2]
        · exact (he (h.trans h'.symm)).elim
      rw [hh,mul_one,Visit.lost,sub_le_iff_le_add']
      exact (P.row.d_le_g _ _).trans (add_le_add le_rfl (P.reject.trans (reject_small s)))
    · push Not at h₂
      rw [P.loss_symm,(B.first X μ).d_pseudo.symm]
      rcases h₁ with h|h <;> rw [h]
      · exact P.fixed old big hj h₂.1 h₂.2 false
      · exact P.fixed old big hj h₂.1 h₂.2 true
  push Not at h₁
  by_cases h₂ : j = B.lo ∨ j = B.hi
  · rcases h₂ with h|h <;> rw [h]
    · exact P.fixed old big hi h₁.1 h₁.2 false
    · exact P.fixed old big hi h₁.1 h₁.2 true
  push Not at h₂
  exact le_of_not_gt fun h => P.clear old big (m := .missing none) hi hj h₁.1 h₁.2 h₂.1 h₂.2
    ⟨present h₁.1 h₁.2,present h₂.1 h₂.2,B.label.injective.ne he⟩ ⟨P.floor _ _ he,h⟩

theorem off : (B.first X μ).Off P.row (P.labels old big) (s.p (-960000)) := by
  refine ⟨P.lost old big,?_⟩
  intro i hi j hj hi₀ hi₁ hj₀ hj₁
  have ha : (B.first X μ).Ends B.lo B.hi := ⟨P.low,P.high⟩
  have h₁ : i ≠ B.lo := fun e => hi₀ (e ▸ ha.ordinary.1)
  have h₂ : i ≠ B.hi := fun e => hi₁ (e ▸ ha.ordinary.2)
  have h₃ : j ≠ B.lo := fun e => hj₀ (e ▸ ha.ordinary.1)
  have h₄ : j ≠ B.hi := fun e => hj₁ (e ▸ ha.ordinary.2)
  by_cases he : i = j
  · rw [he,sub_self,abs_zero,(B.first X μ).d_pseudo.self,mul_zero]
  rw [sub_sub_sub_comm]
  exact le_of_not_gt fun h => P.clear old big (m := .drift) hi hj h₁ h₂ h₃ h₄
    ⟨present h₁ h₂,present h₃ h₄,B.label.injective.ne he⟩ ⟨P.floor _ _ he,h⟩

end Host
end
end SFM.EpochCounts.Marking
