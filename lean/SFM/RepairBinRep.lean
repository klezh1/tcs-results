module

public import SFM.RepairBinKey
public import SFM.MeasuredSampleBinRep

/-!
# Active bin representatives are local

A label sharing a complete slot signature must lie in the same bin
because the plain score is included. All conditions for an active
representative can thus be checked inside that bin. Representatives
survive both a phase-origin translation and relabeling of the quotient.
-/

@[expose] public section
namespace SFM.Repair.Chart

open Finset Phases Phases.Scores MeasuredSample Mesh.Bin
open scoped Classical
noncomputable section

variable {α Ω Ψ ι Z γ : Type} [Fintype α] [Fintype Ω] [Fintype Ψ] [Fintype Z]
    [LinearOrder γ] {c : Chart α Ω ι Z} {d : Chart α Ψ ι Z}

def attached (c : Chart α Ω ι Z) (i j : ι) :=
  keys c.active c.θ (c.e i) = keys c.active c.θ (c.e j)

def membersAt (c : Chart α Ω ι Z) (p : α ↪ γ) (ρ : ℕ → ℝ) (w : ℝ) :=
  restrictRep c.e (labels (c.u.trans p) (ρ ∘ c.active.pos) w c.active c.θ)

omit [Fintype Ω] [Fintype α] [Fintype Z] in
theorem inside_bin {i : ι} {a : Ω}
    (ha : keys c.active c.θ a = keys c.active c.θ (c.e i)) : ∃ j, c.e j = a := by
  have he := congrFun ha none
  apply (c.carrier a).mpr
  rw [← c.carrier.mem i]
  simpa only [keys,c.actual.plain_eq,raw] using he

omit [Fintype α] [Fintype Z] in
theorem membersAt_iff (c : Chart α Ω ι Z) (p : α ↪ γ) (ρ : ℕ → ℝ) (w : ℝ) (i j : ι) :
    c.membersAt p ρ w i = some j ↔
      c.attached j i ∧ (∀ k, c.attached k i → w ≤ ρ (c.active.pos (c.e k))) ∧
      (∀ k, c.attached k i → p (c.wire j) ≤ p (c.wire k)) := by
  let r := c.u.trans p
  let v := ρ ∘ c.active.pos
  let k := keys c.active c.θ
  rw [membersAt,restrict_some]
  change PriceTransport.Mesh.owner r v w k (c.e i) = some (c.e j) ↔ _
  constructor
  · intro h
    obtain ⟨hj,hm⟩ := PriceTransport.Mesh.owner_mem _ _ _ _ h
    refine ⟨(PriceTransport.Mesh.mem_fibre _ _ _).mp hj, ?_,
      fun a ha => hm _ ((PriceTransport.Mesh.mem_fibre _ _ _).mpr ha)⟩
    intro a ha
    by_contra! hx
    have hl := (PriceTransport.Mesh.none_iff r v w k (c.e i)).mpr
      ⟨c.e a, (PriceTransport.Mesh.mem_fibre _ _ _).mpr ha,hx⟩
    cases hl.symm.trans h
  · rintro ⟨hj,hh,hm⟩
    cases h : PriceTransport.Mesh.owner r v w k (c.e i) with
    | none =>
      obtain ⟨a,ha,hx⟩ := (PriceTransport.Mesh.none_iff r v w k _).mp h
      have he := (PriceTransport.Mesh.mem_fibre _ _ _).mp ha
      obtain ⟨l,rfl⟩ := inside_bin (c := c) he
      exact (hx.not_ge (hh l he)).elim
    | some a =>
      obtain ⟨ha,hx⟩ := PriceTransport.Mesh.owner_mem _ _ _ _ h
      have he := (PriceTransport.Mesh.mem_fibre _ _ _).mp ha
      obtain ⟨l,rfl⟩ := inside_bin (c := c) he
      exact congrArg some (r.injective (le_antisymm
        (hx _ ((PriceTransport.Mesh.mem_fibre _ _ _).mpr hj)) (hm l he)))

omit [Fintype Ω] in
theorem normalized (c : Chart α Ω ι Z) (i : ι) (k : Signs Z) :
    Tie.sig c.snapshot (c.wire i) k =
      keys c.active c.θ (c.e i) k + ⌊c.θ*c.birth.K⌋₊ := by
  unfold Tie.sig
  rw [data]
  change (c.birth.localKey (c.birth.state (residue c.birth.K c.θ)) (c.wire i)).2 k = _
  rw [signature_eq c.balanced c.nonneg c.small,wire,Function.Embedding.trans_apply,
    c.collapse.fields _ _ (c.selected (c.e i)), c.collapse.period]
  rfl

omit [Fintype Ω] in
theorem same_sig (c : Chart α Ω ι Z) (i j : ι) :
    c.attached i j ↔ Tie.sig c.snapshot (c.wire i) = Tie.sig c.snapshot (c.wire j) := by
  simp only [attached,funext_iff,normalized,Nat.add_right_cancel_iff]

omit [Fintype Ω] [Fintype Ψ] in
theorem Same.attached (he : c.Same d) (i j : ι) : c.attached i j ↔ d.attached i j := by
  rw [same_sig, same_sig, he.snapshot, he.wire]

theorem Same.reps (he : c.Same d) (p : α ↪ γ) (ρ : ℕ → ℝ) (w : ℝ) :
    c.membersAt p ρ w = d.membersAt p ρ w := by
  funext i
  have hh (j : ι) : c.membersAt p ρ w i = some j ↔ d.membersAt p ρ w i = some j := by
    simp only [membersAt_iff,he.attached,he.positions,he.wire]
  cases ha : c.membersAt p ρ w i with
  | none =>
    cases hb : d.membersAt p ρ w i with
    | none => rfl
    | some j => exact ha.symm.trans ((hh j).mpr hb)
  | some j => exact ((hh j).mp ha).symm

end
end SFM.Repair.Chart
