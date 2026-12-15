module

public import SFM.FilterSlotAttempt

/-!
# Conditional identification slots on an adaptive sweep timeline

Only the public edge and its local price are stored at a merger. A
subsequent sweep covers one of any two birth labels made equal. To read
this fact for all mergers at once, use the last sweep, even if the
epoch expires as soon as this sweep is processed.
-/

@[expose] public section
namespace SFM.FilterSweep
open Finset Movement Resample Information Ticks Budget InformationCost FilterEpoch Timeline
open scoped Classical
noncomputable section

variable {L Ω T : Type*} [Fintype L] [Fintype Ω] {n N : ℕ} {H : History Ω T}
    {X : L → Ω → Bool} {D : Timeline H X n} {s : Scale} {lost : Ω → Prop}

/-- The eligible core can be any set of mutually separated ordinary
birth labels. The two dummy endpoints only fill never-used slots. -/
structure Moves (D : Timeline H X n) (N : ℕ) (s : Scale) where
  core : L → Prop
  separated : ∀ i j, core i → core j → i ≠ j → 0 < born H.μ X (i,j)
  dummy : L × L
  different : dummy.1 ≠ dummy.2
  move : ℕ → Ω → Option (L × L)
  known : ∀ t, ∀ a b, H.info t a = H.info t b → move t a = move t b
  valid : ∀ t < N, ∀ a, 0 < H.μ.p a → ∀ q, move t a = some q →
    core q.1 ∧ core q.2 ∧ q.1 ≠ q.2
  cheap : ∀ t < N, ∀ a, 0 < H.μ.p a → ∀ q, move t a = some q →
    let p := kernel H.μ (H.info t) a
    let z := prob p (D.keep t)
    0 < z ∧ gap (D.keep t) (X q.1) (X q.2) p / z ≤ FilterEpoch.floor s
  fresh : ∀ t u, t < u → u < N → ∀ a, 0 < H.μ.p a → ∀ q r,
    move t a = some q → move u a = some r → q.1 ≠ r.1
  enforce : ∀ t < N, ∀ a, 0 < H.μ.p a → ∀ q, move t a = some q →
    D.keep (t+1) a → X q.1 a = X q.2 a
  refresh : ∀ t < N, ∀ a, 0 < H.μ.p a → ∀ q, move t a = some q →
    ∃ u, t < u ∧ u < N ∧ D.awake u a

namespace Moves
variable (G : Moves D N s)

/-- The last refresh need not be a stopping time. It is used only for
a pathwise injection, never to price a selected pair. -/
def last (D : Timeline H X n) (N : ℕ) (a : Ω) :=
  Nat.findGreatest (fun t => t < N ∧ D.awake t a) N

omit [Fintype L] in
theorem after {t : ℕ} (ht : t < N) {a : Ω} (ha : 0 < H.μ.p a)
    {q : L × L} (he : G.move t a = some q) :
    t < last D N a ∧ last D N a < N ∧ D.awake (last D N a) a := by
  obtain ⟨u, hu, hu', hw⟩ := G.refresh t ht a ha q he
  exact ⟨hu.trans_le (Nat.le_findGreatest hu'.le ⟨hu', hw⟩),
    Nat.findGreatest_spec (P := fun t => t < N ∧ D.awake t a) hu'.le ⟨hu', hw⟩⟩

/-- Columns are compared only on the retained part of the last sweep
fiber. Labels outside the core stay in singleton classes. -/
def column (a : Ω) (i : L) : L ⊕ (Ω → Bool) :=
  let u := last D N a
  if G.core i ∧ u < N ∧ D.awake u a then .inr fun b =>
    if 0 < H.μ.p b ∧ H.info u b = H.info u a ∧ D.keep u b then X i b else false
  else .inl i

def label (a : Ω) (i : L) :=
  letI : Nonempty L := ⟨G.dummy.1⟩
  Function.invFun (G.column a) (G.column a i)

omit [Fintype L] in
theorem label_eq (a : Ω) (i j : L) :
    G.label a i = G.label a j ↔ G.column a i = G.column a j := by
  let _ : Nonempty L := ⟨G.dummy.1⟩
  constructor
  · intro h
    have he (k : L) : G.column a (G.label a k) = G.column a k :=
      Function.invFun_eq ⟨_, rfl⟩
    exact (he i).symm.trans ((congrArg _ h).trans (he j))
  · intro h
    unfold label
    rw [h]

omit [Fintype L] in
theorem identified (retreat : ∀ a t j, t ≤ j → D.keep j a → D.keep t a)
    {t : ℕ} (ht : t < N) {a : Ω} (ha : 0 < H.μ.p a)
    {q : L × L} (he : G.move t a = some q) :
    G.label a q.1 = G.label a q.2 := by
  obtain ⟨hu, hn, hw⟩ := G.after ht ha he
  obtain ⟨hi, hj, _⟩ := G.valid t ht a ha q he
  rw [G.label_eq]
  simp only [column, hi, hj, hn, hw, and_self, ↓reduceIte]
  apply congrArg Sum.inr
  funext b
  split
  · next h =>
    exact G.enforce t ht b h.1 q ((G.known t b a (H.earlier hu.le h.2.1)).trans he)
      (retreat b _ _ hu h.2.2)
  · rfl

theorem covered (V : Legal D N lost) (a : Ω) (ha : 0 < H.μ.p a) (i j : L)
    (hne : i ≠ j) (he : G.label a i = G.label a j) :
    i ∈ (toCover V).vertices a ∨ j ∈ (toCover V).vertices a := by
  rw [G.label_eq, column, column] at he
  split at he <;> split at he
  · rename_i hi hj
    have hu := hi.2.1
    have hz : D.weight (last D N a) a i j = 0 := by
      rw [Timeline.weight, g, current_p _ ha, gap_eq, prob]
      refine sum_eq_zero fun b _ => ?_
      by_cases h : 0 < H.μ.p b ∧ H.info (last D N a) b = H.info (last D N a) a ∧
          D.keep (last D N a) b
      · have hx := congrFun (Sum.inr.inj he) b
        simp only [ite_eq_left h] at hx
        simp [flag, hx]
      · by_cases hk : D.keep (last D N a) b
        · by_cases hb : H.info (last D N a) b = H.info (last D N a) a
          · have hp := le_antisymm (not_lt.mp fun h' => h ⟨h', hb, hk⟩) (H.μ.nonneg b)
            simp [kernel, hp]
          · simp [kernel, hb]
        · simp [flag, hk]
    rw [vertices V]
    by_contra! h
    have h₁ := D.outside_regular _ a hi.2.2 i
      (mem_sdiff.mpr ⟨mem_univ _, fun k => h.1 (D.growing a hu k)⟩) j
      (mem_sdiff.mpr ⟨mem_univ _, fun k => h.2 (D.growing a hu k)⟩)
    rw [hz, mul_zero] at h₁
    exact (G.separated i j hi.1 hj.1 hne).not_ge h₁
  · contradiction
  · contradiction
  · exact (hne (Sum.inl.inj he)).elim

end Moves
end
end SFM.FilterSweep
