module

public import SFM.RestrictionAuditGuardRank

/-!
# Empty evidence between validation and epoch setup

When the posterior is unchanged, the current eligibility graph is
already covered. Rechecking that graph appends no edges and repeating
the current fixed-bit approaches cannot change their sets. The setup
boundary consequently inherits a passed validation.
-/

@[expose] public section
namespace SFM.RestrictionAudit.Guard
open Finset InformationCost Prior Budget FilterBirth
open scoped Classical
noncomputable section

variable {I L Q σ ε : Type} [Fintype I] [Fintype L]
    (X : L → I → Bool) (c : Bool → L) (s : Scale) (n : ℕ)
    {D : Source I Q σ ε} {r u : State I Q σ}

private theorem prefix_graph {W V : ℕ → I → ℝ} {a : ℕ} (d : ℝ)
    (hw : ∀ j < a, W j = V j) : rowGraph X W d a = rowGraph X V d a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    apply Subtype.ext
    simp only [rowGraph, ih (fun j hj => hw j (Nat.lt_succ_of_lt hj)),
      hw a (Nat.lt_succ_self _)]

private theorem idle_graph {W V : ℕ → I → ℝ} {a : ℕ} (d : ℝ)
    (hw : ∀ j ≤ a, W j = V j) (he : V (a+1) = W a) :
    (rowGraph X V d (a+1+1)).val = (rowGraph X W d (a+1)).val := by
  have hc : Crossing.Covers univ (rowEligible X (W a) d) (rowGraph X W d (a+1)).val := by
    rw [rowGraph]
    exact (addition_spec _ _).2.2
  rw [rowGraph]
  simp only [he, ← prefix_graph X d (a := a+1) (fun j hj => hw j (Nat.le_of_lt_succ hj)),
    additions_done hc,List.nil_append]

private theorem idle_star {W V : ℕ → I → ℝ} {a : ℕ} (d : ℝ)
    (hw : ∀ j ≤ a, W j = V j) (he : V (a+1) = W a) (b : Bool) (i : I) :
    rowStar X c V d b (a+1) i = rowStar X c W d b a i := by
  apply sum_congr rfl
  intro j _
  have hj : (∃ k ≤ a+1, rowEligible X (V k) d j (c b)) ↔
      ∃ k ≤ a, rowEligible X (W k) d j (c b) := by
    constructor
    · rintro ⟨k,hk,hq⟩
      rcases hk.eq_or_lt with rfl|hk
      · exact ⟨a,le_rfl,he ▸ hq⟩
      · exact ⟨k,Nat.le_of_lt_succ hk,(hw k (Nat.le_of_lt_succ hk)).symm ▸ hq⟩
    · rintro ⟨k,hk,hq⟩
      exact ⟨k,by omega,(hw k hk) ▸ hq⟩
  simp only [Movement.flag,hj]
  split_ifs <;> rfl

theorem Extends.idle_node (h : Extends D r u)
    (ht : (D.now u).time = (D.now r).time + 1) (he : u.weight = r.weight) (i : I) :
    atNode X c s n D u i ↔ atNode X c s n D r i := by
  have hv : (D.now u).weight ((D.now r).time+1) = (D.now r).weight (D.now r).time := by
    rw [← ht, D.now_weight,D.now_weight,he]
  simp only [atNode,rowFails,ht,rowGraphLoad,idle_graph X _ h.2 hv,idle_star X c _ h.2 hv]

theorem Extends.idle (h : Extends D r u)
    (ht : (D.now u).time = (D.now r).time + 1) (he : u.weight = r.weight) :
    active X c s n D u ↔ active X c s n D r := by
  simp only [active,he,h.idle_node X c s n ht he]

variable {Ω Code A R Y B τ : Type} {S : List Q → Type} [Fintype B]
    (P : Kernels.Problem Ω Code Q A R Y S) (x : I → Ω)
    (p : Plan I Q R Y B σ τ S) (l : List (Letter R B))

theorem idle (hl : l.length = p.length) (h₁ : p.length = 1)
    (hw : D.past u.data =
      (D.past r.data).extend P x D.blank (D.owner r) (D.reject r) r p l)
    (he : u.weight = r.weight) (hr : ¬ active X c s n D r) :
    ¬ active X c s n D u := by
  have ht : (D.now u).time = (D.now r).time + 1 := by
    simp only [Source.now,Memory.put,hw,Memory.extend,hl,h₁]
  exact fun h => hr (((extension P x p l hl hw).idle X c s n ht he).mp h)

end
end SFM.RestrictionAudit.Guard
