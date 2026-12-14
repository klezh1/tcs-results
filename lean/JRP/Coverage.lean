module

public import JRP.Calendar

/-!
Coverage costs and the two assignments on the physical calendar. Tests are
indexed so that different draws with the same marked set count separately.
The fractional assignment uses weight `1/q` on each ticket. We count its
cost before dividing by `q`.
-/

@[expose] public section

namespace JRP
open Finset
open scoped Classical
noncomputable section

def fee {Ω : Type} (S : Finset Ω) (W : Ω → Finset ℕ) (A : Finset (Finset ℕ)) : ℕ :=
  (S.filter (fun i => ∃ X ∈ A, X ⊆ W i)).card

def atoms (T q : ℕ) : Finset (Finset ℕ) := (Icc 1 T).powersetCard q

def batch (T q : ℕ) (F : Rule) (z : ℕ) : Finset (Finset ℕ) :=
  (atoms T q).filter (fun X => F X = z)

def ticket (T q z : ℕ) : Finset (Finset ℕ) :=
  (atoms T q).filter (fun X => z ∈ X)

theorem fee_empty {Ω : Type} (S : Finset Ω) (W : Ω → Finset ℕ) : fee S W ∅ = 0 := by
  simp [fee]

theorem fee_mono {Ω : Type} (S : Finset Ω) (W : Ω → Finset ℕ)
    {A B : Finset (Finset ℕ)} (h : A ⊆ B) : fee S W A ≤ fee S W B := by
  apply card_le_card
  intro i hi
  obtain ⟨hiS, X, hX, hw⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hiS, X, h hX, hw⟩

/-- A test sees a union exactly when it sees either batch. Seeing the
intersection implies seeing both, even when the converse fails. -/
theorem fee_submod {Ω : Type} (S : Finset Ω) (W : Ω → Finset ℕ)
    (A B : Finset (Finset ℕ)) :
    fee S W (A ∪ B) + fee S W (A ∩ B) ≤ fee S W A + fee S W B := by
  let seen (C : Finset (Finset ℕ)) := S.filter (fun i => ∃ X ∈ C, X ⊆ W i)
  have hu : seen (A ∪ B) = seen A ∪ seen B := by
    ext i
    simp only [seen, mem_filter, mem_union, or_and_right, exists_or, and_or_left]
  have hi : seen (A ∩ B) ⊆ seen A ∩ seen B := by
    intro i h
    obtain ⟨hiS, X, hX, hw⟩ := mem_filter.mp h
    obtain ⟨ha, hb⟩ := mem_inter.mp hX
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨hiS, X, ha, hw⟩, mem_filter.mpr ⟨hiS, X, hb, hw⟩⟩
  change (seen (A ∪ B)).card + (seen (A ∩ B)).card ≤ (seen A).card + (seen B).card
  rw [hu, ← card_union_add_card_inter (seen A) (seen B)]
  exact Nat.add_le_add_left (card_le_card hi) _

theorem mem_atoms {T q : ℕ} {X : Finset ℕ} :
    X ∈ atoms T q ↔ X ⊆ Icc 1 T ∧ X.card = q :=
  mem_powersetCard

theorem mem_batch {T q z : ℕ} {X : Finset ℕ} {F : Rule} :
    X ∈ batch T q F z ↔ X ∈ atoms T q ∧ F X = z :=
  mem_filter

theorem mem_ticket {T q z : ℕ} {X : Finset ℕ} :
    X ∈ ticket T q z ↔ X ∈ atoms T q ∧ z ∈ X :=
  mem_filter

theorem ticket_eligible {T q z : ℕ} {X : Finset ℕ} (h : X ∈ ticket T q z) :
    (∃ x ∈ X, x ≤ z) ∧ ∃ x ∈ X, z ≤ x := by
  have hz := (mem_ticket.mp h).2
  exact ⟨⟨z, hz, le_rfl⟩, z, hz, le_rfl⟩

theorem ticket_cover {T q : ℕ} {X : Finset ℕ} (hX : X ∈ atoms T q) :
    ((Icc 1 T).filter (fun z => X ∈ ticket T q z)).card = q := by
  obtain ⟨hsub, hcard⟩ := mem_atoms.mp hX
  have he : (Icc 1 T).filter (fun z => X ∈ ticket T q z) = X := by
    ext z
    simp only [mem_filter, mem_ticket, hX, true_and]
    exact ⟨And.right, fun hz => ⟨hsub hz, hz⟩⟩
  rw [he, hcard]

theorem batch_date {T q : ℕ} {F : Rule} {X : Finset ℕ} (hF : IsSel q T F)
    (hX : X ∈ atoms T q) : F X ∈ Icc 1 T := by
  obtain ⟨hsub, hcard⟩ := mem_atoms.mp hX
  obtain ⟨⟨x, hx, hxz⟩, y, hy, hzy⟩ := hF X hsub hcard
  exact mem_Icc.mpr ⟨(mem_Icc.mp (hsub hx)).1.trans hxz, hzy.trans (mem_Icc.mp (hsub hy)).2⟩

theorem batch_cover {T q : ℕ} {F : Rule} {X : Finset ℕ} (hF : IsSel q T F)
    (hX : X ∈ atoms T q) :
    (Icc 1 T).filter (fun z => X ∈ batch T q F z) = {F X} := by
  ext z
  simp only [mem_filter, mem_batch, hX, true_and, mem_singleton]
  exact ⟨fun h => h.2.symm, by rintro rfl; exact ⟨batch_date hF hX, rfl⟩⟩

/-- Count incidences of a test with a service date in the other order. -/
private theorem sum_fee {Ω : Type} (S : Finset Ω) (W : Ω → Finset ℕ)
    (T : ℕ) (P : ℕ → Finset (Finset ℕ)) :
    ∑ z ∈ Icc 1 T, fee S W (P z) =
      ∑ i ∈ S, ((Icc 1 T).filter (fun z => ∃ X ∈ P z, X ⊆ W i)).card := by
  simp only [fee, card_filter]
  exact sum_comm

/-- A test pays for precisely the distinct dates of its contained requests. -/
theorem integral_bill {Ω : Type} (S : Finset Ω) (W : Ω → Finset ℕ)
    {T q : ℕ} {F : Rule} (hF : IsSel q T F) (hW : ∀ i ∈ S, W i ⊆ Icc 1 T) :
    ∑ z ∈ Icc 1 T, fee S W (batch T q F z) = ∑ i ∈ S, (bill q F (W i)).card := by
  rw [sum_fee]
  refine sum_congr rfl fun i hi => congrArg Finset.card ?_
  ext z
  rw [mem_filter, bill, mem_image]
  constructor
  · rintro ⟨_, X, hx, hw⟩
    obtain ⟨ha, hz⟩ := mem_batch.mp hx
    exact ⟨X, mem_powersetCard.mpr ⟨hw, (mem_atoms.mp ha).2⟩, hz⟩
  · rintro ⟨X, hx, rfl⟩
    obtain ⟨hw, hcard⟩ := mem_powersetCard.mp hx
    have ha : X ∈ atoms T q := mem_atoms.mpr ⟨hw.trans (hW i hi), hcard⟩
    exact ⟨batch_date hF ha, X, mem_batch.mpr ⟨ha, rfl⟩, hw⟩

/-- A test can pay for the ticket at `z` only when `z` is one of its marks. -/
theorem fractional_bill {Ω : Type} (S : Finset Ω) (W : Ω → Finset ℕ)
    (T q : ℕ) :
    ∑ z ∈ Icc 1 T, fee S W (ticket T q z) ≤ ∑ i ∈ S, (W i).card := by
  rw [sum_fee]
  refine sum_le_sum fun i _ => card_le_card ?_
  intro z hz
  obtain ⟨_, X, hx, hw⟩ := mem_filter.mp hz
  exact hw (mem_ticket.mp hx).2

end
end JRP
