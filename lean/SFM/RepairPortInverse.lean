module

public import SFM.RepairPortKey

/-!
# Pulling a current lookup back to an earlier local window

The phase is taken at the current ambient key after recovering the
ordinal pilot. This prescription applies to every key, including
unused ones. Legality, payment and accuracy are needed only on the
installed list.
-/

@[expose] public section
namespace SFM.Repair.Port
open Finset BaseField FiniteMenu.Catalogue InternalPrice.Install RestrictionAudit
open scoped Classical
noncomputable section

variable {n k k' : ℕ} {α α' ι ι' Ω : Type}
    [DecidableEq α] [DecidableEq α']
    {f : Ω → Addr n → ℝ} {ρ : Labels (Fin n) α} {ρ' : Labels (Fin n) α'}
    {paid : List (Addr n)} {S : Finset Ω}
    {pool : List (Instruction α' ι')}
    (L : Port (Fin k) α ι) (L' : Port (Fin k') α' ι')
    (he : k = k')
    (hp : ∀ U, RestrictionAudit.expand ρ (L.side U) =
      RestrictionAudit.expand ρ' (L'.side (U.map (finCongr he).toEmbedding)))

include hp in
theorem table_heq (z : Addr n → ℝ) :
    HEq (fun U => table ρ z (L.side U) - table ρ z (L.side ∅))
      (fun U => table ρ' z (L'.side U) - table ρ' z (L'.side ∅)) := by
  subst k'
  have hh (U) : RestrictionAudit.expand ρ (L.side U) =
      RestrictionAudit.expand ρ' (L'.side U) := by
    simpa only [finCongr_refl,Equiv.refl_toEmbedding,map_refl] using hp U
  apply heq_of_eq
  funext U
  simp only [table,sub_sub_sub_cancel_right,hh]

include hp in
set_option maxHeartbeats 600000 in
theorem pull_lookup (hinj : Function.Injective L.side)
    (a : Word k) (a' : Word k') (has : castWord he a = a')
    (hpool : a'.map (fun I => (L'.push I).anchor) ⊆ pool)
    (W : Lookup L'.atom (RestrictionAudit.expand ρ') pool paid)
    (hW : ∀ o ∈ S, ∀ I : Instruction α' ι', I.anchor ∈ pool →
      I.cost L'.atom (table ρ' (f o)) (W.phase I) ≤ I.target L'.atom (table ρ' (f o))) :
    ∃ T : Lookup L.atom (RestrictionAudit.expand ρ)
        (a.map (fun I => (L.push I).anchor)) paid,
      HEq (stored T.phase ∘ L.push) (stored W.phase ∘ L'.push) ∧
      ∀ o ∈ S, ∀ I : Instruction α ι, I.anchor ∈ a.map (fun I => (L.push I).anchor) →
        I.cost L.atom (table ρ (f o)) (T.phase I) ≤ I.target L.atom (table ρ (f o)) := by
  subst k'
  change a = a' at has
  subst a'
  have hh (U) : RestrictionAudit.expand ρ (L.side U) =
      RestrictionAudit.expand ρ' (L'.side U) := by
    simpa only [finCongr_refl,Equiv.refl_toEmbedding,map_refl] using hp U
  have hs : RestrictionAudit.expand ρ ∘ L.side =
      RestrictionAudit.expand ρ' ∘ L'.side := funext hh
  let τ := fun J : Instruction α ι => W.phase (L'.push (L.retract J).anchor).anchor
  have ht (J : Instruction α ι) (I : Instruction (Fin k) (Fin k))
      (h : (L.push I).anchor = J.anchor) : τ J = W.phase (L'.push I).anchor := by
    unfold τ
    rw [← L.retract_anchor J,← h,L.retract_key hinj,L'.anchor]
  have hk (I : Instruction (Fin k) (Fin k)) (hi : I ∈ a) :
      (L'.push I).anchor.anchor ∈ pool := by
    rw [Instruction.anchor_anchor]
    exact hpool (List.mem_map.mpr ⟨I,hi,rfl⟩)
  have legal (J : Instruction α ι) (hj : J.anchor ∈ a.map (fun I => (L.push I).anchor)) :
      J.phase (τ J) := by
    obtain ⟨I,hi,he'⟩ := List.mem_map.mp hj
    rw [ht J I he',← J.anchor_phase,← he',Instruction.anchor_phase]
    have hh' := W.legal (L'.push I).anchor (hk I hi)
    rw [Instruction.anchor_phase,L'.phase] at hh'
    rw [L.phase]
    exact hh'
  have paidAt (J : Instruction α ι) (hj : J.anchor ∈ a.map (fun I => (L.push I).anchor)) :
      J.physical L.atom (RestrictionAudit.expand ρ) (τ J) ⊆ paid := by
    obtain ⟨I,hi,he'⟩ := List.mem_map.mp hj
    have hw := W.paid (L'.push I).anchor (hk I hi)
    rw [Instruction.physical,Instruction.anchor_reads] at hw
    have hx : (L.push I).physical L.atom (RestrictionAudit.expand ρ)
        (W.phase (L'.push I).anchor) ⊆ paid := by
      rw [L.physical,hs,← L'.physical]
      exact hw
    rw [ht J I he',Instruction.physical,← J.anchor_reads,← he',Instruction.anchor_reads]
    exact hx
  refine ⟨⟨τ,legal,paidAt⟩,?_,?_⟩
  · apply heq_of_eq
    funext I
    exact ht (L.push I).anchor I (Instruction.anchor_anchor _).symm
  intro o ho J hj
  obtain ⟨I,hi,he'⟩ := List.mem_map.mp hj
  have hc := hW o ho (L'.push I).anchor (hk I hi)
  rw [Instruction.anchor_cost,Instruction.anchor_target,
    L'.cost_offset I _ _ (table ρ' (f o) (L'.side ∅)),
    L'.target_offset I _ (table ρ' (f o) (L'.side ∅))] at hc
  change J.cost L.atom (table ρ (f o)) (τ J) ≤ J.target L.atom (table ρ (f o))
  rw [ht J I he',← J.anchor_cost,← J.anchor_target,← he',
    Instruction.anchor_cost,Instruction.anchor_target,
    L.cost_offset I _ _ (table ρ (f o) (L.side ∅)),
    L.target_offset I _ (table ρ (f o) (L.side ∅)),
    eq_of_heq (L.table_heq L' rfl hp (f o))]
  exact hc

end
end SFM.Repair.Port
