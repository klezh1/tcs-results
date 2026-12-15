module

public import SFM.RestrictionAuditQuotient

/-!
# Distinct charged representatives in an adaptive epoch

The chosen pair and the current restriction can depend on the observed
history. Once a first endpoint drops out of the surviving labels, no
later update of that path can select it.
-/

@[expose] public section
namespace SFM.RestrictionAudit.Ground
open scoped Classical
noncomputable section

variable {n N : ℕ} (g : Ground n)

def emits (k k' : Ground g.size) (q : Option (Index n × Index n)) : Prop :=
  match q with
  | none => k' = k
  | some e => ∃ m : Move k, e = (g.origin m.edge.1, g.origin m.edge.2) ∧ k' = m.next

def liveOrigins (k : Ground g.size) := Set.range (g.origin ∘ k.origin)

variable {g} {k k' : Ground g.size} {q : Option (Index n × Index n)}

theorem emits.subset (h : g.emits k k' q) : g.liveOrigins k' ⊆ g.liveOrigins k := by
  cases q with
  | none =>
    change k' = k at h
    exact h ▸ Set.Subset.rfl
  | some e =>
    obtain ⟨m,_,rfl⟩ := h
    rintro _ ⟨i,rfl⟩
    obtain ⟨j,hj,_⟩ := m.original i
    exact ⟨j, congrArg g.origin hj.symm⟩

theorem emits.charged {e : Index n × Index n} (h : g.emits k k' (some e)) :
    e.1 ∈ g.liveOrigins k ∧ e.2 ∈ g.liveOrigins k ∧ e.1 ≠ e.2 ∧ e.1 ∉ g.liveOrigins k' := by
  obtain ⟨m,rfl,rfl⟩ := h
  exact ⟨⟨m.first,rfl⟩,⟨m.second,rfl⟩,fun he => m.edge_distinct (g.origin_injective he),
    fun ⟨i,hi⟩ => m.absent i (g.origin_injective hi)⟩

theorem fresh_origin {trace : ℕ → Ground g.size} {move : ℕ → Option (Index n × Index n)}
    (step : ∀ i < N, g.emits (trace i) (trace (i+1)) (move i))
    {t u : ℕ} (htu : t < u) (hu : u < N) {q r : Index n × Index n}
    (ht : move t = some q) (hr : move u = some r) : q.1 ≠ r.1 := by
  have hq := step t (htu.trans hu)
  have hs := step u hu
  rw [ht] at hq
  rw [hr] at hs
  have hsub : g.liveOrigins (trace u) ⊆ g.liveOrigins (trace (t+1)) := by
    have ht' : t+1 ≤ u := htu
    clear hs hr htu
    induction u, ht' using Nat.le_induction with
    | base => exact Set.Subset.rfl
    | succ i _ ih => exact (step i (by omega)).subset.trans (ih (by omega))
  exact fun he => hq.charged.2.2.2 (he ▸ hsub hs.charged.1)

end
end SFM.RestrictionAudit.Ground
