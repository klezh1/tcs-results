module
public import SFM.EpochCountsLocal

/-!
# Launching the center from local prior rows

This construction takes the current and stored ordinary likelihoods,
a retained-event predicate on the possible rows, and the old public
ledger. It does not take an execution history, stopping time or posterior
on complete trajectories. The current greedy extension suffices for
the ordinary support test.
-/

@[expose] public section
namespace SFM.EpochCounts.Names
open Finset Movement Resample Information Ticks Ticks.History Budget CenterUpdate
open scoped Classical
noncomputable section

variable {α L Ω : Type*} [Fintype Ω] {n : ℕ} {s : Scale}
  (B : Names α L) (X : L → Ω → Bool) (μ ν : Law Ω)

def visit (G : Ω → Prop) (hg : 1/2 ≤ prob ν.p G) : Visit α Ω :=
  ⟨ν,fun i => X (B.label i),G,hg⟩

def first := ordinary (fun i => X (B.label i)) μ.p μ.nonneg μ.total

def coeff (s : Scale) := Density.birth s (B.first X μ) B.free

theorem dense (s : Scale) :
    Density.dense s (B.first X μ) B.free =
      {x | ∃ W : Finset L, W ⊆ B.free.map B.label ∧ s.p 31680000 ≤ W.card ∧
        ∀ k ∈ W, |x - means X μ.p k| ≤ s.p (-960000)/20} := by
  ext x
  constructor
  · rintro ⟨W,hw,hc,h⟩
    refine ⟨W.map B.label,map_subset_map.mpr hw,by rw [card_map]; exact hc,?_⟩
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hk
    exact h i hi
  · rintro ⟨W,hw,hc,h⟩
    obtain ⟨V,hV,rfl⟩ := subset_map_iff.mp hw
    rw [card_map] at hc
    exact ⟨V,hV,hc,fun i hi => h _ (mem_map.mpr ⟨i,hi,rfl⟩)⟩

theorem coefficient_eq (s : Scale) (i : α) :
    (B.coeff X μ s).a i = (Readout.raw X μ.p).coeff s (B.free.map B.label) (B.label i) := by
  rw [coeff,Density.birth,Readout.coeff]
  dsimp only
  rw [B.dense X μ s]
  rfl

theorem direct (s : Scale) (r : ℝ) (i j : α) :
    (B.coeff X μ s).direct r i j =
    let x := Readout.raw X μ.p
    let q := x.coeff s (B.free.map B.label)
    let d := x.d (B.label i) (B.label j)
    birthMetric s (q (B.label i)) (q (B.label j)) d (x.p (B.label i) - x.p (B.label j)) + r * d := by
  rw [Coefficients.direct,Coefficients.base,offset_eq,B.coefficient_eq X μ s,B.coefficient_eq X μ s]
  rfl

variable [Fintype α] [Fintype L] (D : Grid s n) (P : Ledger L D.Radius) (birth t : ℕ)

def after :=
  P.after s D.radius t (some (B.launch birth (Readout.raw X μ.p))) (Readout.raw X ν.p)

def now := B.stack D (B.after X μ ν D P birth t) birth

def list := (B.now X μ ν D P birth t).stored (decks D (B.first X μ)) t

def separated (s : Scale) :=
  ∀ i j, i ≠ j → s.p (-32000032) ≤ (B.first X μ).d i j

variable {G : Ω → Prop}

theorem clear (hg : 1/2 ≤ prob ν.p G) (hp : P.Valid t) (hd : B.separated X μ s) :
    (B.now X μ ν D P birth t).Clear t (B.coeff X μ s) (B.visit X ν G hg) B.lo B.hi := by
  intro k i hi j hj hi₀ hi₁ hj₀ hj₁
  by_cases he : i = j
  · rw [he,sub_self,abs_zero,Grid.radius,((B.coeff X μ s).direct_pseudo (D.positive k.val).le).self,
      mul_zero]
  let z := B.launch birth (Readout.raw X μ.p)
  have h₁ : B.label i ∈ z.active := mem_map.mpr ⟨_,B.included i hi₀ hi₁,rfl⟩
  have h₂ : B.label j ∈ z.active := mem_map.mpr ⟨_,B.included j hj₀ hj₁,rfl⟩
  by_contra! hq
  rw [B.direct X μ s,sub_sub_sub_comm] at hq
  have hf : z.fails s (D.radius k) (Readout.raw X ν.p) (B.label i,B.label j) := ⟨hd _ _ he,hq⟩
  rcases P.hit hp s D.radius z (Readout.raw X ν.p) k h₁ h₂ hf with hx|hx
  · exact hi ((B.member _ _ _ _ _).mpr ⟨hi₀,hx⟩)
  · exact hj ((B.member _ _ _ _ _).mpr ⟨hj₀,hx⟩)

/-- There are no trajectory-wide hypotheses. All checks use the birth
or current row law, sizes, and the state produced from the public prefix. -/
def ready (hg : 1/2 ≤ prob ν.p G) (hp : P.Valid t) (hd : B.separated X μ s)
    (h₁ : ∀ x, X (B.label B.lo) x = false) (h₂ : ∀ x, X (B.label B.hi) x = true)
    (hn : 2 ≤ n) (ha : s.n = (n:ℝ)) (hc : Fintype.card α ≤ n+2)
    (hm : (matchingFactor n : ℝ)^4 ≤ s.p 1)
    (hs : (B.now X μ ν D P birth t).Live t)
    (hf : (B.first X μ).Fresh (B.visit X ν G hg) (s.p (-4)))
    (hr : 1 - prob ν.p G ≤ s.p (-31360000)) :
    CenterUpdate.Ready (B.coeff X μ s) (B.visit X ν G hg)
      (B.list X μ ν D P birth t) (s.p (-3) / 16) :=
  (B.now X μ ν D P birth t).for_center (lo := B.lo) (hi := B.hi)
    t (B.coeff X μ s) (decks D (B.first X μ))
    hn ha hc hm hd hs ⟨h₁,h₂⟩ ⟨h₁,h₂⟩ hf
    (B.clear X μ ν D P birth t hg hp hd) hr

end
end SFM.EpochCounts.Names
