module

public import SFM.FilterBirthChecks

/-!
# Birth validity on the actual history

The local test reads only graph registrations already made. Its virtual
failure event over all times is bounded under the original ordinary law.
A successful test at the current posterior then implies both simultaneous
matching and endpoint bounds at that same posterior.
-/

@[expose] public section
namespace SFM.FilterBirth
open Finset Movement Resample Information Ticks Budget InformationCost
open scoped Classical
noncomputable section

variable {Ω T L : Type*} [Fintype Ω] [Fintype L] (H : History Ω T)
  (X : L → Ω → Bool) (z : Bool → L) (s : Scale) (n : ℕ) {C N : ℕ}

def graphLoad (d : ℝ) (t : ℕ) (a : Ω) : ℝ :=
  Crossing.crossing (fun i => X i a) (priorGraph H X d (t+1) a).val

def fails (t : ℕ) (a : Ω) :=
  ∃ l ∈ (univ : Finset (Levels n)),
    bound s * unit l < graphLoad H X (unit l) t a ∨
    bound s * unit l < star H X (unit l) (z false) t a ∨
    bound s * unit l < star H X (unit l) (z true) t a

theorem graph_bound (l : Levels n) :
    bound s * prob H.μ.p (fun a => bound s * unit l < graphLoad H X (unit l) N a)
      ≤ Journal.size L := by
  let empty := fun (_ : Unit) (_ : Ω) => (none : Option ℕ)
  let J := books H X s n N empty l
  refine le_trans ?_ ((markov J (B := bound s) (unit_pos l)).trans
    (J.registration_bound ((registered _ _ _ _ _ _).graph l)))
  apply mul_le_mul_of_nonneg_left _ (s.nn _)
  apply prob_mono H.μ.nonneg
  intro a ha
  refine ⟨stamp L N, stamp_le L le_rfl, ?_⟩
  rw [count, show J = books H X s n N empty l by rfl, current_edges]
  exact ha

variable {s n}

theorem fails_mono {i j : ℕ} (h : i ≤ j) (a : Ω) (hf : fails H X z s n i a) :
    fails H X z s n j a := by
  obtain ⟨l, hl, he⟩ := hf
  refine ⟨l, hl, ?_⟩
  rcases he with h₁ | h₂ | h₃
  · left
    have hm : Monotone (fun k => graphLoad H X (unit l) k a) := by
      apply monotone_nat_of_le_succ
      intro k
      rw [graphLoad, graphLoad, graph_succ _ _ _ (k+1), Crossing.crossing_append]
      exact Nat.cast_le.mpr (Nat.le_add_left _ _)
    exact h₁.trans_le (hm h)
  · exact .inr (.inl (h₂.trans_le (star_mono _ _ _ _ _ h)))
  · exact .inr (.inr (h₃.trans_le (star_mono _ _ _ _ _ h)))

/-- This bound counts even the virtual check that stops the process. -/
theorem all_visits (F : Bounds s L n C (horizon L N)) :
    prob H.μ.p (fun a => ∃ t, t ≤ N ∧ fails H X z s n t a) ≤ s.p (-2) := by
  have hm : ∀ a, (∃ t, t ≤ N ∧ fails H X z s n t a) → fails H X z s n N a := by
    rintro a ⟨t, ht, he⟩
    exact fails_mono H X z ht a he
  refine (prob_mono H.μ.nonneg hm).trans ?_
  apply le_of_mul_le_mul_left _ (s.positive 32000003)
  rw [s.mul]
  refine le_trans ?_ (union_cost F)
  let g := fun (l : Levels n) a => bound s * unit l < graphLoad H X (unit l) N a
  let f := fun b (l : Levels n) a => bound s * unit l < star H X (unit l) (z b) N a
  let E := fun (l : Levels n) a => g l a ∨ f false l a ∨ f true l a
  have hb : 0 ≤ bound s := s.nn _
  refine (mul_le_mul_of_nonneg_left (Exclusion.union_le H.μ univ E) hb).trans ?_
  rw [mul_sum]
  suffices ∀ l ∈ (univ : Finset (Levels n)), bound s * prob H.μ.p (E l) ≤
      Journal.size L + 2 * Fintype.card L by
    simpa only [sum_const, card_univ, nsmul_eq_mul] using sum_le_sum this
  intro l _
  have h₁ := Epoch.split_event H.μ (E l) (g l)
    (fun a => f false l a ∨ f true l a) (fun _ h => h)
  have h₂ := Epoch.split_event H.μ (fun a => f false l a ∨ f true l a)
    (f false l) (f true l) (fun _ h => h)
  refine (mul_le_mul_of_nonneg_left (h₁.trans (add_le_add le_rfl h₂)) hb).trans ?_
  rw [mul_add, mul_add, two_mul]
  exact add_le_add (graph_bound H X s n l) (add_le_add
    (star_markov H X _ _ _ (unit_pos l)) (star_markov H X _ _ _ (unit_pos l)))

def close (p : Ω → ℝ) (d : ℝ) (i j : L) :=
  prob p (fun x => X i x ≠ X j x) ≤ d

/-- A property of the birth distribution and its support. -/
structure Valid (s : Scale) (n : ℕ) (μ : Law Ω) : Prop where
  matching : ∀ l : Levels n, ∀ a, 0 < μ.p a → ∀ M, Crossing.Matching univ M →
    Crossing.Uses (close X μ.p (unit l)) M →
    (Crossing.crossing (fun i => X i a) M : ℝ) ≤ bound s * unit l
  fixed : ∀ l : Levels n, ∀ a, 0 < μ.p a → ∀ b,
    (∑ i, flag (fun x => close X μ.p (unit l) i (z b) ∧ X i x ≠ X (z b) x) a)
      ≤ bound s * unit l

theorem at_birth (u : Stop H) {a : Ω} (ha : 0 < H.μ.p a)
    (hs : ∀ x, 0 < kernel H.μ u.view a x → ¬ fails H X z s n (u.time a) x) :
    Valid X z s n (startLaw u ha) := by
  have he (x : Ω) (hx : 0 < (startLaw u ha).p x) :
      (startLaw u ha).p = kernel H.μ (H.info (u.time a)) x := by
    change kernel H.μ u.view a = _
    rw [Stop.row, fiber_eq _ _ (u.view_sound (RelativeGain.positive_view u hx))]
  constructor
  · intro l x hx M hm hg
    rw [he x hx] at hg
    refine le_trans (Nat.cast_le.mpr ((complete H X (unit l) (u.time a) x).matching
      (fun i => X i x) hm hg)) ?_
    exact le_of_not_gt fun hh => hs x hx ⟨l, mem_univ _, .inl hh⟩
  · intro l x hx b
    refine le_trans ?_ (show star H X (unit l) (z b) (u.time a) x ≤ bound s * unit l by
      apply le_of_not_gt
      intro hh
      cases b
      · exact hs x hx ⟨l, mem_univ _, .inr (.inl hh)⟩
      · exact hs x hx ⟨l, mem_univ _, .inr (.inr hh)⟩)
    rw [he x hx]
    apply sum_le_sum
    intro i _
    unfold flag
    split
    · next h =>
      have h' : approached H X (unit l) (z b) i (u.time a) x := ⟨_, le_rfl, h.1⟩
      rw [ite_eq_left (And.intro h' h.2)]
    · split <;> simp

end
end SFM.FilterBirth
