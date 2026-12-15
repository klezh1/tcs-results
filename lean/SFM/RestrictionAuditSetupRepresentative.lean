module

public import SFM.RestrictionAuditSetupStamp

/-!
# A common choice of conditional calibration experiment

An admissible experiment may initially depend on the entire posterior.
Convert it to a law on ticket descriptions, then choose one such law
for each admissible finite set and paid-address set. Nothing downstream
needs the original calibration distribution, only its error bound.
-/

@[expose] public section
namespace SFM.RestrictionAudit.Setup
open Finset MeasuredSample PriceTransport
open scoped Classical
noncomputable section

variable {α Y : Type} [Fintype α] [DecidableEq α]
    {h : History α} {C S : Finset (Stamp α)} {q b : ℕ} {δ : ℝ}
    {E : History α → Y → Prop} {P : Table α → Y → Prop} {c : Y → Table α → ℝ}
    {v : Goal α Y}

def Valid (h : History α) (q b : ℕ) (δ : ℝ) (S : Finset (Stamp α)) (w : Goal α (Stamp α)) :=
  Timed h q b (Ticket (accept S)) w ∧
    ∀ f, IsSubmodular f → w f (miss (hit f)) ≤ δ

def sampler (U : Finset (Finset α)) (q b : ℕ) (δ : ℝ) (S : Finset (Stamp α)) :
    Goal α (Stamp α) :=
  if h : ∃ w, Valid U.toList q b δ S w then h.choose else fun _ _ => 0

theorem recover (hv : ∃ w, Valid h q b δ S w) :
    Valid h q b δ S (sampler h.toFinset q b δ S) := by
  obtain ⟨v,hv,hg⟩ := hv
  have hu : ∃ w, Valid h.toFinset.toList q b δ S w :=
    ⟨v,hv.extend (canonical_list _),hg⟩
  rw [sampler,dite_eq_left hu]
  exact ⟨hu.choose_spec.1.extend (from_list _),hu.choose_spec.2⟩

theorem representative
    (ht : Timed h q b (Ticket E) v) (ha : ∀ f, IsSubmodular f → v f (miss (P f)) ≤ δ)
    (hc : ∀ l y, E l y → encode E P c y ∈ C) :
    Valid h q b δ (image E P c C) (sampler h.toFinset q b δ (image E P c C)) := by
  apply recover
  refine ⟨fun f g => v f (fun y => g (encode E P c y)), ?_, ?_⟩
  · refine Ticket.post ht (d := 0) (e := 0)
      (k := fun y _ g => g (encode E P c y)) ?_
    intro l _ y hy
    exact Ticket.fixed (encode_paid (hc l y (Ticket.get hy)) hy)
  · exact ha

theorem transfer [Nonempty Y] {l : History α} {s : Stamp α}
    (hs : accept (image E P c C) l s) :
    E l (decode E P c s) ∧ c (decode E P c s) = s.cost ∧
      ∀ f, P f (decode E P c s) = hit f s :=
  ⟨Ticket.get (decode_paid hs),decode_cost hs.1,decode_correct hs.1⟩

end
end SFM.RestrictionAudit.Setup
