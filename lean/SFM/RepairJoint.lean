module

public import SFM.RepairJointBudget

/-!
# A physical installation and reset including the absolute sampler

The inputs to these bounds are local tap counts, movement data and
the installed history. All prices refer to the original table. The
old and current live alphabets may be different. The extra charge in
an installation can cover independent initialization work.
-/

@[expose] public section
namespace SFM.Repair.Program

open Finset Budget MeasuredSample PriceTransport
open scoped Classical
noncomputable section

variable {α β γ ι κ Z K I J : Type} [Fintype α] [Fintype β] [Fintype ι] [Fintype κ]
    [Fintype Z] [DecidableEq α] [DecidableEq β] [DecidableEq ι] [DecidableEq κ]
    [LinearOrder γ] {A : Model α β γ ι Z} {B : Model α β γ κ Z}
    (p : Program α K I β)
    {N T R P C G : ℕ} {x y : Layout α K} {u : Reset}
    {s : Scale} {U : Finset α} {D : Finset J} {a b : J → ℕ}
    {F : I → Finset (Finset β)} {h : History β} {Θ : Finset ℝ}

def need (p : Program α K I β) (x : Layout α K) (B : Model α β γ κ Z) (N : ℕ) :=
  p.keep x ∪ B.initialBook N

theorem first_holds (x : Layout α K) (F : I → Finset (Finset β))
    (B : Model α β γ κ Z) (N : ℕ) (h : History β) :
    p.need x B N ⊆ (extend (extend h (p.first x F)) (B.initialBook N)).toFinset := by
  intro q hq
  refine List.mem_toFinset.mpr (mem_extend.mpr ?_)
  rcases mem_union.mp hq with he | he
  · exact Or.inr (mem_extend.mpr (Or.inl (mem_union_left _
      (mem_union_left _ (mem_union_right _ he)))))
  exact Or.inl he

theorem first_price (hl : p.Local P u x) (hi : p.Initial x F P T)
    (ha : A.Plateaus T) (hx : A.old = x.pos)
    (ht : Θ.card ≤ R) (hr : Model.reserve α Z N G R C ≤ P)
    (hp : 1 ≤ P) (ho : 64 * (P : ℝ)^4 ≤ s.p 1)
    (hf : BirthFits s (univ.image x.pos).card T u.factor u.large P)
    {z : ℝ} (hz : z ≤ 12 * (P:ℝ)^4 * s.p 31999936) (h : History β) :
    ((((fresh h (p.first x F)).length + A.initialTotal N G Θ
      (extend h (p.first x F)) : ℕ)) : ℝ) + z ≤ s.p 1 * s.p 31999936 := by
  have hh := Model.install_bound ha ht hr (extend h (p.first x F))
  rw [hx] at hh
  exact joint_initial hp ho hf
    ((fresh_card _ _).trans (p.initial_count hl hi)) hh hz

def resetTotal (p : Program α K I β) (y : Layout α K)
    (B : Model α β γ κ Z) (A : Model α β γ ι Z) (U : Finset α)
    (N G : ℕ) (Θ : Finset ℝ) (h : History β) :=
  (fresh h (p.allReads y)).length +
    ((fresh (extend h (p.allReads y)) (A.phaseBooks N Θ)).length +
      B.allCharges A U N G Θ)

theorem reset_total_price (hl : p.Local P u y) (hm : Motion u x y U D a b)
    (ha : B.Changes A U u.jump) (he : p.need x B N ⊆ h.toFinset)
    (hθ : ∀ t ∈ Θ, 0 ≤ t ∧ t ≤ 1) (hc : A.step * (2^N : ℕ) ≤ 4 * C)
    (ht : Θ.card ≤ R) (hr : Model.reserve α Z N G R C ≤ P)
    (hp : 1 ≤ P) (ho : 64 * (((2*P : ℕ) : ℝ))^4 ≤ s.p 1) (hf : Fits s P u) :
    (p.resetTotal y B A U N G Θ h : ℝ) ≤ s.p 1 * s.p 24277718 := by
  obtain ⟨h₁,h₂⟩ := union_subset_iff.mp he
  have h₃ : B.initialBook N ⊆ (extend h (p.allReads y)).toFinset :=
    fun _ hq => List.mem_toFinset.mpr (mem_extend.mpr (Or.inr (List.mem_toFinset.mp (h₂ hq))))
  refine joint_reset hp ho hf (p.physical_cost hl hm h₁) ((ha.bound hθ hc h₃ ht hr).trans ?_)
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ hm.moved) _)

variable {Y : Type} {decoder : Decoder β Y} {goal : Goal β Y} {q bits : ℕ}

theorem complete_reset (hl : p.Local P u y) (hm : Motion u x y U D a b)
    (ha : B.Changes A U u.jump) (he : p.need x B N ⊆ h.toFinset)
    (hθ : ∀ t ∈ Θ, 0 ≤ t ∧ t ≤ 1) (hc : A.step * (2^N : ℕ) ≤ 4 * C)
    (ht : Θ.card ≤ R) (hr : Model.reserve α Z N G R C ≤ P)
    (hp : 1 ≤ P) (ho : 64 * (((2*P : ℕ) : ℝ))^4 ≤ s.p 1) (hf : Fits s P u)
    (hv : ∀ l : History β, h ⊆ l → p.allReads y ⊆ l.toFinset →
      (∀ t ∈ Θ, ∀ n ≤ N, A.Ready n t l) →
      Timed l (q + B.allCharges A U N G Θ) bits decoder goal) :
    ∃ d : ℕ, (d : ℝ) ≤ s.p 1 * s.p 24277718 ∧ Timed h (q+d) bits decoder goal := by
  refine ⟨_,p.reset_total_price hl hm ha he hθ hc ht hr hp ho hf,?_⟩
  let k := extend h (p.allReads y)
  let l := extend k (A.phaseBooks N Θ)
  have h₁ : h ⊆ l := fun _ hi =>
    mem_extend.mpr (Or.inr (mem_extend.mpr (Or.inr hi)))
  have h₂ : p.allReads y ⊆ l.toFinset := fun _ hi =>
    List.mem_toFinset.mpr (mem_extend.mpr (Or.inr (mem_extend.mpr (Or.inl hi))))
  have h₃ := Model.simultaneous_ready (A := A) hθ
    (extend_contains k (A.phaseBooks N Θ))
  have hh := Model.timed_batch (p.allReads y)
    (Model.timed_batch (A.phaseBooks N Θ) (hv l h₁ h₂ h₃))
  refine hh.mono ?_ le_rfl
  unfold resetTotal
  omega

end
end SFM.Repair.Program
