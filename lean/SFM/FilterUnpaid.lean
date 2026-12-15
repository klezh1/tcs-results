module

public import SFM.FilterSlotRetire

/-!
# Unpaid crossings really form matching segments

An insertion not charged to a large-gap retirement remains present at
any later sweep for which its outside endpoint is still outside. New
registrations are disjoint from this surviving matching. This proves
the two endpoint injections without any extra assumptions on counts.
-/

@[expose] public section
namespace SFM.FilterSweep.Timeline
open Finset Movement Resample Information Ticks Budget InformationCost FilterEpoch
open scoped Classical
noncomputable section

variable {L Ω T : Type*} [Fintype L] [Fintype Ω] {n N : ℕ} {H : History Ω T}
  {X : L → Ω → Bool} {lost : Ω → Prop}
  (D : Timeline H X n) (l : Levels n)

def unpaid (N : ℕ) (a : Ω) := chosen (D.additions l N) a \ chosen (D.expensive l N) a

variable {D l} {a : Ω} {i j : CrossId L N}

theorem unpaid_iff :
    i ∈ D.unpaid l N a ↔ (D.additions l N).active i a ∧ ¬(D.expensive l N).active i a := by
  simp [unpaid, chosen]

theorem added (hi : i ∈ D.unpaid l N a) :
    (key i).2 ∈ D.outside l (key i).1.val a := (unpaid_iff.mp hi).1

theorem past (hi : i ∈ D.unpaid l N a) :
    (key i).2.1 ∈ (D.frame ((key i).1.val+1) a).cover ∧
      (key i).2.2 ∉ (D.frame ((key i).1.val+1) a).cover := by
  have h := D.outside_short l (key i).1.val a _ _ (added hi)
  exact ⟨h.2.1, h.2.2.1⟩

theorem survives (hi : i ∈ D.unpaid l N a) {t : ℕ}
    (ht : (key i).1.val < t) (ht' : t < N)
    (h : (key i).2.2 ∉ (D.frame (t+1) a).cover) :
    (key i).2 ∈ D.kept l t a := by
  have he : t < D.endTime l i a := by
    by_contra! he
    have h₀ := unpaid_iff.mp hi
    exact h₀.2 ⟨h₀.1, he.trans_lt ht', fun hh => h (D.growing a (Nat.succ_le_succ he) hh)⟩
  have hn (k) (h₁ : (key i).1.val < k) (h₂ : k ≤ t) :
      ¬D.retire l (key i).2.1 (key i).2.2 k a := by
    intro hh
    exact he.not_ge ((D.end_le_iff l i a t).mpr ⟨k, h₂, .inr ⟨h₁, hh⟩⟩)
  have hkeep (k) (hk : (key i).1.val < k) (hkt : k ≤ t) :
      (key i).2 ∈ ((D.frame k a).data l).outer := by
    induction k with
    | zero => omega
    | succ k ih =>
      rw [D.outside_next]
      rcases (Nat.le_of_lt_succ hk).eq_or_lt with hh | hh
      · exact List.mem_append.mpr (.inl (hh ▸ added hi))
      · have hl := (D.kept_iff l k a (key i).2.1 (key i).2.2).mpr
          ⟨ih hh (by omega), hn k hh (by omega)⟩
        exact List.mem_append.mpr (.inr hl)
  exact (D.kept_iff l t a _ _).mpr ⟨hkeep t ht le_rfl, hn t ht le_rfl⟩

theorem outer_matching (D : Timeline H X n) (l : Levels n) (t : ℕ) (a : Ω) :
    Crossing.Matching univ (D.outside l t a ++ D.kept l t a) := by
  rw [← D.outside_next]
  exact ((D.frame (t+1) a).data l).pairing

theorem unpaid_ordered (hi : i ∈ D.unpaid l N a) (hj : j ∈ D.unpaid l N a)
    (hne : i ≠ j) (ht : (key i).1.val ≤ (key j).1.val)
    (h : (key i).2.2 ∉ (D.frame ((key j).1.val+1) a).cover) :
    Disjoint (ends (key i).2) (ends (key j).2) := by
  have hm := D.outer_matching l (key j).1.val a
  rcases ht.eq_or_lt with he | he
  · have hx : (key i).2 ≠ (key j).2 := by
      intro hh
      apply hne
      exact (Fintype.equivFin (CrossKey L N)).symm.injective (Prod.ext (Fin.ext he) hh)
    have hi' := added hi
    rw [he] at hi'
    exact separate hm _ _ (List.mem_append.mpr (.inl hi'))
      (List.mem_append.mpr (.inl (added hj))) hx
  · have hk := survives hi he (key j).1.isLt h
    have hx : (key i).2 ≠ (key j).2 := fun hh =>
      (List.nodup_append.mp (distinct hm)).2.2 _ (added hj) _ hk hh.symm
    exact separate hm _ _ (List.mem_append.mpr (.inr hk))
      (List.mem_append.mpr (.inl (added hj))) hx

theorem unpaid_disjoint (hi : i ∈ D.unpaid l N a) (hj : j ∈ D.unpaid l N a)
    (hne : i ≠ j)
    (h : (D.frame ((key i).1.val+1) a).cover ⊆ (D.frame ((key j).1.val+1) a).cover)
    (ho : (key i).2.2 ∉ (D.frame ((key j).1.val+1) a).cover) :
    Disjoint (ends (key i).2) (ends (key j).2) := by
  rcases le_total (key i).1.val (key j).1.val with ht | ht
  · exact unpaid_ordered hi hj hne ht ho
  · exact (unpaid_ordered hj hi (Ne.symm hne) ht (fun e => (past hj).2 (h e))).symm

def replacements (V : Legal D N lost) (l : Levels n) (a : Ω) :
    Replacements ((toCover V).vertices a) (D.unpaid l N a) (fun i => (key i).2) where
  past i := (D.frame ((key i).1.val+1) a).cover
  growing i _ := by rw [vertices]; exact D.growing a (key i).1.isLt
  inside _ h := (past h).1
  outside _ h := (past h).2
  ordered i _ j _ := (le_total ((key i).1.val+1) ((key j).1.val+1)).imp (D.growing a) (D.growing a)
  matching _ hi _ hj := unpaid_disjoint hi hj

end
end SFM.FilterSweep.Timeline
