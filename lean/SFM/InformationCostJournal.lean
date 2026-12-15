module

public import SFM.InformationCostGraph
public import SFM.InformationCostExpiry

/-!
# The information journals on an arbitrary history

Given any finite law and refining sequence of public histories, the
journals below install the crossing graphs at the current posterior.
Every removal has its own slot at the end of the corresponding batch.
No removal or signed difference is added to the public observations.
-/

@[expose] public section
namespace SFM.InformationCost
open Finset Budget Resample Movement Ticks Information
open scoped Classical
noncomputable section

variable {L Ω T ι ε : Type*} [Fintype L] [Fintype Ω]
    (H : History Ω T) (X : L → Ω → Bool) (s : Scale) (n R : ℕ)
    (erase : ε → Ω → Option ℕ)

/-- The graph and flag slots are disjoint. The entire batch is installed
before moving on to the next observation, including a virtual check. -/
def books (l : Levels n) : Journal (stretch L H) X (horizon L R) (unit l) where
  edge := entry H X (unit l)
  known := entry_public H X (unit l)
  rare := fun _ _ _ _ _ _ he => entry_rare H X (unit l) he
  erased k a := s.p (-31360000) ≤ unit l ∧ ∃ e, liftErase L erase e a = some k
  separate := by
    rintro k a ⟨_, e, he⟩
    rw [liftErase] at he
    cases h : erase e a with
    | none => simp [h] at he
    | some t =>
      simp only [h, Option.map_some, Option.some.injEq] at he
      exact he ▸ entry_none H X (unit l) t a

private theorem take_step {α : Type*} (A : List α) (r : ℕ) :
    A[r]?.toList ++ (A.take r).reverse = (A.take (r+1)).reverse := by
  by_cases h : r < A.length
  · rw [List.take_succ_eq_append_getElem h, List.reverse_append, List.getElem?_eq_getElem h]
    simp
  · have hh := le_of_not_gt h
    rw [List.take_of_length_le hh, List.take_of_length_le (hh.trans (Nat.le_succ _)),
      List.getElem?_eq_none hh]
    simp

theorem prefix_edges (l : Levels n) (a : Ω) (t : ℕ) {r : ℕ} (hr : r ≤ slots L) :
    (books H X s n R erase l).edges a (slots L * t + r) =
      (((batch H X (unit l) t a).reverse.take r).reverse ++
        (books H X s n R erase l).edges a (slots L * t)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc, Journal.edges, ih (Nat.le_of_succ_le hr)]
    change (entry H X (unit l) (slots L * t + r) a).toList ++ _ = _
    rw [entry_at H X (unit l) hr, ← List.append_assoc, take_step]

theorem block_edges (l : Levels n) (a : Ω) (t : ℕ) {r : ℕ}
    (hl : capacity L ≤ r) (hr : r ≤ slots L) :
    (books H X s n R erase l).edges a (slots L * t + r) =
      batch H X (unit l) t a ++ (books H X s n R erase l).edges a (slots L * t) := by
  have h : (batch H X (unit l) t a).reverse.length ≤ r := by
    rw [List.length_reverse]
    exact (batch_length _ _ _ _ _).trans hl
  rw [prefix_edges _ _ _ _ _ _ _ _ _ hr, List.take_of_length_le h, List.reverse_reverse]

theorem earlier_edges (l : Levels n) (a : Ω) (t : ℕ) :
    (books H X s n R erase l).edges a (slots L * t) = (priorGraph H X (unit l) t a).val := by
  induction t with
  | zero => simp [Journal.edges, priorGraph]
  | succ t ih =>
    rw [Nat.mul_succ, block_edges _ _ _ _ _ _ _ _ _ (by unfold slots; omega) le_rfl,
      ih, graph_succ]

/-- The graph read at a public visit includes the entire new batch. -/
theorem current_edges (l : Levels n) (a : Ω) (t : ℕ) :
    (books H X s n R erase l).edges a (stamp L t) =
      (priorGraph H X (unit l) (t+1) a).val := by
  rw [stamp, block_edges _ _ _ _ _ _ _ _ _ (Nat.le_succ _)
    (by unfold slots; omega), earlier_edges, graph_succ]

theorem registered :
    Registered (books H X s n R erase) (liftErase L erase) s := by
  refine ⟨fun l a _ => ?_, fun _ _ _ _ h => h⟩
  change Crossing.History univ ((books H X s n R erase l).edges a (slots L * (R+1)))
  rw [earlier_edges]
  exact (priorGraph H X (unit l) (R+1) a).property

theorem decoder (u : Stop H) (a : Ω) :
    RelativeGain.Registered unit (books H X s n R erase) (lift L u) a := by
  intro l
  rw [lift_row, Stop.row]
  change Crossing.Covers univ (eligible H X (unit l) (u.time a) a)
    ((books H X s n R erase l).edges a (stamp L (u.time a)))
  rw [current_edges]
  exact complete _ _ _ _ _

private theorem after_birth (t b : ℕ) :
    slots L * b ≤ flagSlot L t ↔ b ≤ t := by
  constructor
  · intro he
    by_contra! h
    have hlt := Nat.mul_le_mul_left (slots L) (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at hlt
    unfold flagSlot slots at *
    omega
  · intro h
    exact (Nat.mul_le_mul_left _ h).trans (Nat.le_add_right _ _)

private theorem before_visit (t j : ℕ) :
    flagSlot L t < stamp L j ↔ t ≤ j := by
  rw [← Nat.succ_le_iff, Nat.succ_eq_add_one, flag_slot]
  exact (stamp_strict L).le_iff_le

/-- On the current launch fiber the public birth time initializes a
new flag. An epoch need only have one possible removal slot along
each actual path. Other paths and other epochs can have different slots. -/
theorem decoder_flag (u : Stop H) (a : Ω) (G : Ω → Prop) (birth : ℕ)
    (hg : ∀ x, 0 < kernel H.μ u.view a x →
      (G x ↔ ∀ t, birth ≤ t → t ≤ u.time a → ¬ ∃ e, erase e x = some t)) :
    RelativeGain.Erasures unit (books H X s n R erase) (lift L u) a (s.p (-31360000)) G := by
  refine ⟨slots L * birth, fun l hl x hx => ?_⟩
  rw [lift_row] at hx
  rw [hg x hx]
  constructor
  · rintro h k hk hk' ⟨_, e, he⟩
    unfold liftErase at he
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp he
    exact h t ((after_birth (L := L) t birth).mp hk)
      ((before_visit (L := L) t (u.time a)).mp hk') ⟨e, ht⟩
  · rintro h t ht ht' ⟨e, he⟩
    exact h (flagSlot L t) ((after_birth (L := L) t birth).mpr ht)
      ((before_visit (L := L) t (u.time a)).mpr ht') ⟨hl, e, by simp [liftErase, he]⟩

end
end SFM.InformationCost
