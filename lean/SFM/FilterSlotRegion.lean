module

public import SFM.FilterRoll

/-!
# The adaptive dyadic registration certificate

The stored histories at every prefix are the images of the activated
slots. The same slots produce both the global expected registration
bound and the pointwise comparison to the running cut counter.
-/

@[expose] public section
namespace SFM.FilterSweep.Timeline
open Finset Movement Resample Information Ticks Budget InformationCost FilterEpoch
open scoped Classical
noncomputable section

variable {L Ω T : Type*} [Fintype L] [Fintype Ω] {n N : ℕ} {H : History Ω T}
    {X : L → Ω → Bool} {lost : Ω → Prop}
    (D : Timeline H X n) (l : Levels n)

def innerList (N : ℕ) (a : Ω) := through (D.innerBatch l a (N := N))
def outerList (N : ℕ) (a : Ω) := through (D.outerBatch l a (N := N))

theorem inner_mem (a : Ω) (i : InnerId L N) (t : ℕ) :
    i ∈ D.innerList l N a t ↔ (index i).1.val < t ∧ (D.inserts l N).active i a :=
  through_mem _ (fun i => (index i).1) (D.inner_time l a) i t

theorem outer_mem_at (a : Ω) (i : CrossId L N) (t : ℕ) :
    i ∈ D.outerList l N a t ↔ (key i).1.val < t ∧ (D.additions l N).active i a := by
  rw [outerList, through_mem _ (fun i => (key i).1) (D.outer_time l a), D.outer_mem]

theorem inner_unique (N : ℕ) (a : Ω) (t : ℕ) : (D.innerList l N a t).Nodup :=
  through_nodup _ (fun i => (index i).1) (D.inner_time l a) (D.inner_nodup l a) t

theorem outer_unique (N : ℕ) (a : Ω) (t : ℕ) : (D.outerList l N a t).Nodup :=
  through_nodup _ (fun i => (key i).1) (D.outer_time l a) (D.outer_nodup l a) t

theorem inner_graph (a : Ω) (t : ℕ) (ht : t ≤ N) :
    (D.innerList l N a t).map (fun i => (index i).2.2) = ((D.frame t a).data l).inside := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h : t < N := ht
    rw [D.inside_next, innerList, through, dite_eq_left h, List.map_append, D.inner_map,
      ← ih h.le]
    rfl

theorem outer_graph (a : Ω) (t : ℕ) (ht : t ≤ N) :
    (D.outerList l N a t).map (fun i => (key i).2) = (D.frame t a).receipts l := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h : t < N := ht
    rw [D.receipts_next, outerList, through, dite_eq_left h, List.map_append, D.outer_map,
      ← ih h.le]
    rfl

variable {D} (V : Legal D N lost)

def ordered (V : Legal D N lost) (a : Ω) :
    Inserted ((toCover V).vertices a) (chosen (D.inserts l N) a) (fun i => (index i).2.2) where
  order := D.innerList l N a N
  complete := by
    let _ : DecidableEq (InnerId L N) := fun _ _ => Classical.propDecidable _
    ext i
    rw [List.mem_toFinset, D.inner_mem, and_iff_right (index i).1.isLt]
    simp [chosen]
  unique := D.inner_unique _ _ _ _
  history := by
    rw [vertices, inner_graph _ _ _ _ le_rfl]
    exact ((D.frame N a).data l).history

def toRegion (V : Legal D N lost) (l : Levels n) :
    Region (toCover V) (CrossId L N) (InnerId L N) (unit l) where
  add := D.additions l N
  retire := D.expensive l N
  outer i := (key i).2
  entry := D.entry
  exit := D.exit l
  nested i := D.nested l i V
  cheap := D.entry_cheap l
  costly := D.exit_costly l
  unpaid a _ := by
    letI : DecidableEq (CrossId L N) := fun _ _ => Classical.propDecidable _
    have he : D.unpaid l N a = chosen (D.additions l N) a \ chosen (D.expensive l N) a := by
      ext i
      simp [unpaid, chosen]
    rw [← he]
    exact replacements V l a
  insert := D.inserts l N
  inner i := (index i).2.2
  keep i := D.keep (index i).1.val
  short i a ha hi := by
    have hh := (D.inner_short l i a hi).2
    rw [weight, g, current_p _ ha] at hh
    change gap _ _ _ (kernel H.μ (launch H (index i).1).view a) ≤ _
    rw [Stop.row]
    exact hh
  history a _ := ordered l V a

include V in
omit [Fintype L] in
theorem old_keep (a : Ω) (t : ℕ) (ht : t < N) (hw : D.awake t a) (hk : D.keep t a)
    (i : ℕ) (hi : i < t+1) (hi' : D.awake i a) : D.keep i a := by
  rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | he
  · exact hk
  · exact V.nested a i t he ht hi' hw hk

/-- A birth-conditional crossing charge for the whole registered list
on the next store, at a world still retained just before the check. -/
theorem bill_le (V : Legal D N lost) (a : Ω) (t : ℕ) (ht : t < N)
    (hw : D.awake t a) (hk : D.keep t a) :
    bill X (D.frame (t+1) a) a l ≤ (toRegion V l).counter a := by
  rw [Region.counter_eq, bill, Crossing.crossing_append, Nat.cast_add, add_comm,
    ← D.inner_graph l a (t+1) ht, ← D.outer_graph l a (t+1) ht]
  apply add_le_add
  · apply slots_cross (D.additions l N) (fun i => (key i).2) D.entry
      a _ (D.outer_unique l N a _)
    intro i hi
    obtain ⟨hi, he⟩ := (D.outer_mem_at l a i _).mp hi
    exact ⟨he, old_keep V a t ht hw hk _ hi (D.outside_short l _ _ _ _ he).1⟩
  · apply slots_cross (D.inserts l N) (fun i => (index i).2.2) (fun i => D.keep (index i).1.val)
      a _ (D.inner_unique l N a _)
    intro i hi
    obtain ⟨hi, he⟩ := (D.inner_mem l a i _).mp hi
    exact ⟨he, old_keep V a t ht hw hk _ hi (D.inner_short l i a he).1⟩

theorem overflow (V : Legal D N lost) (s : Scale) (a : Ω) (t : ℕ) (ht : t < N)
    (hw : D.awake t a) (hk : D.keep t a) (hc : ¬within X s (D.frame (t+1) a) a) :
    ∃ l ∈ univ, (toRegion V l).excessive s a := by
  unfold within at hc
  push Not at hc
  obtain ⟨l, hl⟩ := hc
  exact ⟨l, mem_univ _, hl.trans_le (bill_le l V a t ht hw hk)⟩

end
end SFM.FilterSweep.Timeline
