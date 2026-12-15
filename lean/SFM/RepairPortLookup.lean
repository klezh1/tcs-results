module

public import SFM.RepairPortLaw
public import SFM.RelativeGainLookup

/-!
# Carrying calibrated pilot phases across a changed watch

The local key uses only the atoms on this interval. On any new layout
with the same expanded lower sets, the *same* phase is legal, uses
exactly the old physical addresses, and remains accurate on every
surviving row. Choice of a phase can be made before revealing the row.
-/

@[expose] public section
namespace SFM.Repair.Port

open Finset BaseField InternalPrice.Install FiniteMenu.Catalogue
open scoped Classical
noncomputable section

variable {B α ι α' ι' Ω : Type} {n : ℕ} [DecidableEq α]
  {A : ι → Finset α} {proj : Finset α → Addr n}
  {paid : List (Addr n)} {S : Finset Ω} {f : Ω → Finset α → ℝ}

theorem funded_iff (a : List (Instruction α ι)) :
    Funded A proj (a.map Instruction.anchor) paid S f ↔
      ∀ I ∈ a, ∃ t, I.phase t ∧ I.physical A proj t ⊆ paid ∧
        ∀ o ∈ S, I.cost A (f o) t ≤ I.target A (f o) := by
  constructor
  · rintro ⟨W,hW⟩ I hI
    have hk : I.anchor ∈ a.map Instruction.anchor := List.mem_map_of_mem hI
    exact ⟨W.phase I,W.legal I hk,W.paid I hk,fun o ho => hW o ho I hk⟩
  intro h
  have hp (J : Instruction α ι) (hJ : J.anchor ∈ a.map Instruction.anchor) :
      ∃ t, J.phase t ∧ J.physical A proj t ⊆ paid ∧
        ∀ o ∈ S, J.cost A (f o) t ≤ J.target A (f o) := by
    obtain ⟨I,hI,he⟩ := List.mem_map.mp hJ
    obtain ⟨t,hl,hr,hg⟩ := h I hI
    refine ⟨t,?_,?_,?_⟩
    · rw [← J.anchor_phase,← he,I.anchor_phase]
      exact hl
    · rw [Instruction.physical,← J.anchor_reads,← he,I.anchor_reads]
      exact hr
    intro o ho
    rw [← J.anchor_cost,← J.anchor_target,← he,I.anchor_cost,I.anchor_target]
    exact hg o ho
  let τ := fun J : Instruction α ι =>
    if hJ : J.anchor ∈ a.map Instruction.anchor then (hp J hJ).choose else 0
  have ht (J : Instruction α ι) (hJ : J.anchor ∈ a.map Instruction.anchor) :
      τ J = (hp J hJ).choose := dite_eq_left hJ
  refine ⟨⟨τ,?_,?_⟩,?_⟩
  · intro J hJ
    rw [ht J hJ]
    exact (hp J hJ).choose_spec.1
  · intro J hJ
    rw [ht J hJ]
    exact (hp J hJ).choose_spec.2.1
  intro o ho J hJ
  change J.cost A (f o) (τ J) ≤ J.target A (f o)
  rw [ht J hJ]
  exact (hp J hJ).choose_spec.2.2 o ho

variable (L : Port B α ι) [DecidableEq B] (a : List (Instruction B B))

theorem local_funded :
    Funded L.atom proj ((a.map L.push).map Instruction.anchor) paid S f ↔
      Funded atOne (proj ∘ L.side) (a.map Instruction.anchor) paid S
        (fun o U => f o (L.side U) - f o (L.side ∅)) := by
  rw [funded_iff,funded_iff]
  constructor
  · intro h I hi
    obtain ⟨t,ht,hp,hg⟩ := h (L.push I) (List.mem_map_of_mem hi)
    rw [L.physical] at hp
    refine ⟨t,ht,hp,?_⟩
    intro o ho
    rw [← L.cost_offset,← L.target_offset]
    exact hg o ho
  intro h J hJ
  obtain ⟨I,hi,rfl⟩ := List.mem_map.mp hJ
  obtain ⟨t,ht,hp,hg⟩ := h I hi
  rw [← L.physical] at hp
  refine ⟨t,ht,hp,?_⟩
  intro o ho
  rw [L.cost_offset I (f o) t (f o (L.side ∅)),L.target_offset I (f o) (f o (L.side ∅))]
  exact hg o ho

variable [DecidableEq α'] {proj' : Finset α' → Addr n} {paid' : List (Addr n)}
  {f' : Ω → Finset α' → ℝ} {oldpool : List (Instruction α ι)}

theorem transfer (L' : Port B α' ι') (a : List (Instruction B B))
    (hL : ((a.map L.push).map Instruction.anchor) ⊆ oldpool)
    (hp : ∀ U, proj (L.side U) = proj' (L'.side U))
    (hf : ∀ o ∈ S, ∀ U, f o (L.side U) - f o (L.side ∅) =
      f' o (L'.side U) - f' o (L'.side ∅))
    (hh : paid ⊆ paid') (hok : Funded L.atom proj oldpool paid S f) :
    Funded L'.atom proj' ((a.map L'.push).map Instruction.anchor) paid' S f' := by
  have ho := (L.local_funded a).mp (hok.restrict hL hh (Subset.refl _))
  apply (L'.local_funded a).mpr
  have he : proj ∘ L.side = proj' ∘ L'.side := funext hp
  rw [he] at ho
  obtain ⟨T,hT⟩ := ho
  refine ⟨T,?_⟩
  intro o ho I hi
  have hh' := hT o ho I hi
  change I.cost atOne (fun U => f o (L.side U) - f o (L.side ∅)) (T.phase I) ≤
    I.target atOne (fun U => f o (L.side U) - f o (L.side ∅)) at hh'
  rw [funext (hf o ho)] at hh'
  exact hh'

end
end SFM.Repair.Port
