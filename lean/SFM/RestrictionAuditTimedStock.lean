module

public import SFM.RestrictionAuditSignedStock
public import SFM.MeasuredSampleTimedMinor

/-!
# A fixed size bound for every compiled signed experiment in a catalogue

Histories can have arbitrary length, but only the set of paid local
addresses is needed. Pick a policy for each possible set, design,
query budget and signal budget. Take its full projected height including
the possible signed answers, over every physical address map and offset.
-/

@[expose] public section
namespace SFM.RestrictionAudit.Signed
open Finset Kernels FiniteMenu MeasuredSample PriceTransport
open scoped Classical
noncomputable section

variable {α I : Type} [Fintype α] [DecidableEq α]
    {h : History α} {d : PairDraw (Table α) I} {q b : ℕ}

theorem script_of_timed (hc : Timed h q b (reader α I) d.payoff) :
    ∃ A : Script h d q, A.signals = b := by
  obtain ⟨F,hb⟩ := hc
  obtain ⟨p,hs,hp⟩ := hb F (Subset.refl _) h (List.Subset.refl _)
  exact ⟨⟨F,b,p,hs,hp⟩,rfl⟩

namespace Stock

variable (C : Finset (PairDraw (Table α) I)) (Q B : ℕ)

abbrev Case := {z : Finset (Finset α) × ↥C × Fin (Q+1) × Fin (B+1) //
  Timed z.1.toList z.2.2.1.val z.2.2.2.val (reader α I) z.2.1.val.payoff}

def height (n : ℕ) :=
  univ.sup fun z : Case C Q B =>
    (script_of_timed z.property).choose.height (Finset (Fin n))

variable {n : ℕ} (P : Global n)

theorem bounded (hc : Timed h q b (reader α I) d.payoff) (hd : d ∈ C)
    (hq : q ≤ Q) (hb : b ≤ B) (ha : height C Q B n ≤ P.bound) :
    ∃ A : Script h.toFinset.toList d q, A.signals = b ∧
      A.height (Finset (Fin n)) ≤ P.bound := by
  have hc' : Timed h.toFinset.toList q b (reader α I) d.payoff :=
    hc.extend (fun {_} hw => by simpa using hw)
  let z : Case C Q B := ⟨(h.toFinset,⟨d,hd⟩,⟨q,Nat.lt_succ_of_le hq⟩,
    ⟨b,Nat.lt_succ_of_le hb⟩),hc'⟩
  refine ⟨(script_of_timed hc').choose, (script_of_timed hc').choose_spec, ?_⟩
  exact (le_sup (f := fun w : Case C Q B =>
    (script_of_timed w.property).choose.height (Finset (Fin n))) (mem_univ z)).trans ha

theorem global_reader {Ω : Type} {ν : SlabSlack.Law Ω}
    {φ : Finset α → Finset (Fin n)} {o : Option (Finset (Fin n))}
    {paid : List (Finset (Fin n))}
    {x : Ω → {f : Finset (Fin n) → ℝ // IsSubmodular f}}
    (hc : Timed h q b (reader α I) d.payoff) (hd : d ∈ C)
    (hq : q ≤ Q) (hb : b ≤ B) (ha : height C Q B n ≤ P.bound)
    (hl : ∀ a ∈ h, φ a ∈ paid) (ho : (offset o).Supported paid)
    (r : Menu.Signs P.I) (hr : ∀ i ∈ ν.support, observe P.target (x i).val paid = r)
    (hs : ∀ i ∈ ν.support, IsSubmodular (localTable φ o (x i).val)) :
    Nonempty (Reader ν x (fun i => localTable φ o (x i).val) paid d
      P.aggregate P.target q b) := by
  obtain ⟨A,hb',ha'⟩ := bounded C Q B P hc hd hq hb ha
  rw [← hb']
  exact A.global_reader P ha' (fun a hw => hl a (by simpa using hw)) ho r hr hs

end Stock

end
end SFM.RestrictionAudit.Signed
