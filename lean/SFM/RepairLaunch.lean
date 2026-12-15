module

public import SFM.RepairJoint
public import SFM.RepairRequested
public import SFM.RepairRelaxed

/-!
# Launch and reuse of the measured channels

The start buys the birth data and services an arbitrary finite list
of contemporaneous requested phases. A later comparison can use any
live quotient atlas, including a fresh small-carrier encoding.
-/

@[expose] public section
namespace SFM.Repair

open Finset Budget MeasuredSample PriceTransport
open scoped Classical
noncomputable section

variable {s : Scale} {u : Reset} {N T R P C G : ℕ}

theorem physical_relaxed {δ c : ℝ} (hp : 8194 ≤ P)
    (hδ : s.p (-32000384) ≤ 128 * δ)
    (hm : (u.moved : ℝ) ≤ s.p 2944000) (hz : (u.marks : ℝ) ≤ s.p 2240064)
    (hj : u.jump = jumpCap s) (hc : 128 * c ≤ P)
    (hb : (u.primary : ℝ) * δ ≤ c * s.p (-15871936))
    (hr : (u.sparse : ℝ) * δ ≤ s.n ^ ((-1:ℝ)/3))
    (hl : (u.large : ℝ) ≤ P * s.p 21333334)
    (hf : (u.factor : ℝ) ≤ P * s.p 64) : Relaxed s P u :=
  ⟨physical_fits hp hδ hm (by change ((0:ℕ):ℝ) ≤ _; rw [Nat.cast_zero]; exact s.nn _)
    hj hc hb hr hl hf,hz.trans (s.mono (by decide))⟩

namespace Program

variable {α β γ ι κ Z K I J : Type} [Fintype α] [Fintype β] [Fintype ι] [Fintype κ]
    [Fintype Z] [DecidableEq α] [DecidableEq β] [DecidableEq ι] [DecidableEq κ]
    [LinearOrder γ] {A : Model α β γ ι Z} {B : Model α β γ κ Z}
    (p : Program α K I β) {x y : Layout α K}
    {U : Finset α} {D : Finset J} {a b : J → ℕ}
    {F : I → Finset (Finset β)} {h : History β} {Θ : Finset ℝ}
    {Y : Type} {decoder : Decoder β Y} {goal : Goal β Y} {q bits : ℕ}

theorem launch (hl : p.Local P u x) (hi : p.Initial x F P T)
    (ha : A.Plateaus T) (hx : A.old = x.pos)
    (hθ : ∀ t ∈ Θ, 0 ≤ t ∧ t ≤ 1)
    (ht : Θ.card ≤ R) (hr : Model.reserve α Z N G R C ≤ P)
    (hp : 1 ≤ P) (ho : 64 * (P:ℝ)^4 ≤ s.p 1)
    (hf : BirthFits s (univ.image x.pos).card T u.factor u.large P)
    {z : ℝ} (hz : z ≤ 12 * (P:ℝ)^4 * s.p 31999936)
    (hv : ∀ l : History β, h ⊆ l → p.first x F ⊆ l.toFinset →
      p.need x A N ⊆ l.toFinset → (∀ t ∈ Θ, ∀ n ≤ N, A.Ready n t l) →
      Timed l (q + A.namesCharge N G + A.allCharges A ∅ N G Θ) bits decoder goal) :
    ∃ d : ℕ, (d : ℝ) + z ≤ s.p 1 * s.p 31999936 ∧ Timed h (q+d) bits decoder goal := by
  let k := extend h (p.first x F)
  have hs : ∀ l : History β, k ⊆ l → h ⊆ l ∧ p.first x F ⊆ l.toFinset := by
    intro l he
    exact ⟨fun _ hh => he (mem_extend.mpr (Or.inr hh)),
      fun _ ha => List.mem_toFinset.mpr (he (mem_extend.mpr (Or.inl ha)))⟩
  have hb : Timed k (q + (2*(univ.image A.old).card+T+1)*P) bits decoder goal := by
    apply Model.requested_timed ha hθ ht hr
    intro l he hb hready
    obtain ⟨hsub,hpaid⟩ := hs l he
    refine hv l hsub hpaid (union_subset ?_ hb) hready
    exact fun _ hq => hpaid (mem_union_left _
      (mem_union_left _ (mem_union_right _ hq)))
  rw [hx] at hb
  have hi' := (fresh_card h _).trans (p.initial_count hl hi)
  refine ⟨_,joint_initial hp ho hf hi' (le_refl _) hz,?_⟩
  exact (Model.timed_batch _ hb).mono (by omega) le_rfl

theorem reuse (hl : p.Local P u y) (hm : Motion u x y U D a b)
    (ha : B.Changes A U u.jump) (he : p.need x B N ⊆ h.toFinset)
    (hθ : ∀ t ∈ Θ, 0 ≤ t ∧ t ≤ 1) (hc : A.step * (2^N : ℕ) ≤ 4 * C)
    (ht : Θ.card ≤ R) (hr : Model.reserve α Z N G R C ≤ P)
    (hp : 1 ≤ P) (ho : 64 * (((2*P : ℕ) : ℝ))^4 ≤ s.p 1) (hf : Relaxed s P u)
    (hv : ∀ l : History β, h ⊆ l → p.allReads y ⊆ l.toFinset →
      (∀ t ∈ Θ, ∀ n ≤ N, A.Ready n t l) →
      Timed l (q + B.allCharges A U N G Θ) bits decoder goal) :
    ∃ d : ℕ, (d : ℝ) ≤ s.p 1 * s.p 24277718 ∧ Timed h (q+d) bits decoder goal := by
  let k := extend h (p.allReads y)
  obtain ⟨h₁,h₂⟩ := union_subset_iff.mp he
  have h₃ : B.initialBook N ⊆ k.toFinset :=
    fun _ hq => List.mem_toFinset.mpr (mem_extend.mpr (Or.inr (List.mem_toFinset.mp (h₂ hq))))
  have hm' := (ha.bound hθ hc h₃ ht hr).trans (Nat.mul_le_mul_right _
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hm.moved) _))
  refine ⟨_,relaxed_reset hp ho hf (p.physical_cost hl hm h₁) hm',?_⟩
  let r := A.phaseBooks N Θ
  let l := extend k r
  have hk : h ⊆ l := fun _ hi =>
    mem_extend.mpr (Or.inr (mem_extend.mpr (Or.inr hi)))
  have hr' : p.allReads y ⊆ l.toFinset := fun _ hi =>
    List.mem_toFinset.mpr (mem_extend.mpr (Or.inr (mem_extend.mpr (Or.inl hi))))
  have hready := Model.simultaneous_ready (A := A) hθ (extend_contains k r)
  have hh := Model.timed_batch (p.allReads y) (Model.timed_batch r (hv l hk hr' hready))
  refine hh.mono ?_ le_rfl
  dsimp only [k,r]
  omega

end Program
end
end SFM.Repair
