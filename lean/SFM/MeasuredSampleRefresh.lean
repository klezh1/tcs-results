module

public import SFM.PriceTransportCollect
public import SFM.RepairBinTransfer

/-!
# Rebuilding a changing family of tickets

Only the dirty indices are installed. Clean entries may come from
earlier tickets on different carriers. A reusable entry must already
be paid and retain its validity under the old record invariant.
The estimate charges new failure probability only to rebuilt entries.
-/

@[expose] public section
namespace SFM.MeasuredSample

open Finset PriceTransport
open scoped Classical
noncomputable section

variable {α Y : Type}

def Reusable (h : History α) (E : History α → Y → Prop) (P : Table α → Y → Prop)
    (good : Table α → Prop) : Prop :=
  ∃ y : Y, (Ticket E).paid h y ∧ ∀ f, good f → P f y

namespace Reusable

variable {ι : Type} [DecidableEq ι] {U : ι → Type} {h : History α}
    {E : ∀ i, History α → U i → Prop} {P : ∀ i, Table α → U i → Prop}
    {S D : Finset ι} {good : Table α → Prop}

def fill (S D : Finset ι) (d : ∀ i, U i)
    (hr : ∀ i ∈ S, i ∉ D → Reusable h (E i) (P i) good)
    (y : ∀ i, U i) (i : ι) : U i :=
  if hi : i ∈ S then if hj : i ∈ D then y i else (hr i hi hj).choose else d i

theorem fill_paid (d : ∀ i, U i)
    (hr : ∀ i ∈ S, i ∉ D → Reusable h (E i) (P i) good)
    {l : History α} (hl : h ⊆ l) (y : ∀ i, U i) (hy : Ticket.collected (S ∩ D) d E l y) :
    Ticket.collected S d E l (fill S D d hr y) := by
  constructor
  · intro i hi
    rw [fill, dite_eq_left hi]
    by_cases hj : i ∈ D
    · rw [dite_eq_left hj]
      exact hy.1 i (mem_inter.mpr ⟨hi,hj⟩)
    · rw [dite_eq_right hj]
      exact (hr i hi hj).choose_spec.1 l hl
  · intro i hi
    exact dite_eq_right hi

theorem fill_correct (d : ∀ i, U i)
    (hr : ∀ i ∈ S, i ∉ D → Reusable h (E i) (P i) good)
    {f : Table α} (hf : good f) (y : ∀ i, U i) (hy : Ticket.correct (S ∩ D) P f y) :
    Ticket.correct S P f (fill S D d hr y) := by
  intro i hi
  rw [fill, dite_eq_left hi]
  by_cases hj : i ∈ D
  · rw [dite_eq_left hj]
    exact hy i (mem_inter.mpr ⟨hi,hj⟩)
  · rw [dite_eq_right hj]
    exact (hr i hi hj).choose_spec.2 f hf

variable [Fintype α] [DecidableEq α] {q b : ℕ} {ε : ℝ}

theorem patch (d : ∀ i, U i) (hr : ∀ i ∈ S, i ∉ D → Reusable h (E i) (P i) good)
    {v : Goal α (∀ i, U i)} (hv : Timed h q b (Ticket (Ticket.collected (S ∩ D) d E)) v)
    (he : ∀ f, IsSubmodular f → v f (miss (Ticket.correct (S ∩ D) P f)) ≤ ε) :
    ∃ w, Timed h q b (Ticket (Ticket.collected S d E)) w ∧
      ∀ f, IsSubmodular f → w f (miss (fun y => good f → Ticket.correct S P f y)) ≤ ε := by
  refine ⟨_, Ticket.map hv (fill S D d hr) (fun _ hl y hy => fill_paid d hr hl y hy), ?_⟩
  intro f hf
  refine le_trans ((Ticket.expectation hv hf).mono (k := miss (Ticket.correct (S ∩ D) P f)) ?_)
    (he _ hf)
  intro y _
  by_cases hy : Ticket.correct (S ∩ D) P f y
  · have hc : good f → Ticket.correct S P f (fill S D d hr y) :=
      fun hg => fill_correct d hr hg y hy
    simp only [miss, ite_eq_left hc, ite_eq_left hy, le_refl]
  · unfold miss
    split_ifs <;> norm_num

end Reusable

namespace Mesh.Bin

variable {ι β δ : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    [LinearOrder β] [LinearOrder δ] {h l : History α}
    {p q : Bin α ι β δ} {a : Records ι} {L R k : ℕ}

omit [LinearOrder δ] in
theorem Stocked.mono (ha : p.Stocked L R k h a) (hl : h ⊆ l) :
    p.Stocked L R k l a :=
  ⟨fun i hi => ⟨(ha.1 i hi).1.mono hl,(ha.1 i hi).2⟩,ha.2⟩

theorem Stocked.reusable {good : Table α → Prop} (ha : p.Stocked L R k h a)
    (hc : Repair.SameBin p q) (hg : ∀ f, good f → p.Correct f a L) :
    Reusable h (q.Stocked L R k) (fun f y => q.Correct f y L) good :=
  ⟨Repair.SameBin.carry p q a, fun _ hl => (hc.stocked ha).mono hl,
    fun f hf => hc.correct (hg f hf)⟩

end Mesh.Bin
end
end SFM.MeasuredSample
