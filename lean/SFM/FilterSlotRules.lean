module

public import SFM.FilterSlotMoves

/-!
# Deriving first-loss certificates from the individual flag updates

One public slot is available for each ordered pair and tick. The pair
itself is chosen at the public node, so two incompatible histories can
use different pairs at the same tick.
-/

@[expose] public section
namespace SFM.FilterSweep.Moves
open Finset Movement Resample Information Ticks Budget InformationCost FilterEpoch Timeline
open scoped Classical
noncomputable section

variable {L Ω T : Type*} [Fintype L] [Fintype Ω] {n N : ℕ} {H : History Ω T}
    {X : L → Ω → Bool} {D : Timeline H X n} {s : Scale} {lost : Ω → Prop}
    (G : Moves D N s) (V : Legal D N lost)
    (retreat : ∀ a t j, t ≤ j → D.keep j a → D.keep t a)

def slots : Epoch.Selections Ω (CrossId L N) (ℕ × T) where
  view i := (launch H (key i).1).view
  active i a := G.move (key i).1.val a = some (key i).2
  publicChoice i a b he := by
    rw [G.known _ a b (show H.info (key i).1.val a =
      H.info (key i).1.val b from (Prod.mk.inj he).2)]

def pair (i : CrossId L N) : L × L :=
  if (key i).2.1 ≠ (key i).2.2 then (key i).2 else G.dummy

theorem pair_eq (i : CrossId L N) (a : Ω) (ha : 0 < H.μ.p a) (hi : G.slots.active i a) :
    G.pair i = (key i).2 :=
  ite_eq_left (G.valid _ (key i).1.isLt a ha _ hi).2.2

theorem unique (a : Ω) (ha : 0 < H.μ.p a) {i j : CrossId L N} (hi : G.slots.active i a)
    (hj : G.slots.active j a) (he : (G.pair i).1 = (G.pair j).1) : i = j := by
  rw [G.pair_eq i a ha hi, G.pair_eq j a ha hj] at he
  change G.move (key i).1.val a = some (key i).2 at hi
  change G.move (key j).1.val a = some (key j).2 at hj
  rcases lt_trichotomy (key i).1.val (key j).1.val with h | h | h
  · exact (G.fresh _ _ h (key j).1.isLt a ha _ _ hi hj he).elim
  · rw [h] at hi
    apply (Fintype.equivFin (CrossKey L N)).symm.injective
    exact Prod.ext (Fin.ext h) (Option.some.inj (hi.symm.trans hj))
  · exact (G.fresh _ _ h (key i).1.isLt a ha _ _ hj hi he.symm).elim

def merges (G : Moves D N s) (V : Legal D N lost)
    (retreat : ∀ a t j, t ≤ j → D.keep j a → D.keep t a) :
    Merges (toCover V) (CrossId L N) s where
  slot := G.slots
  edge := G.pair
  keep i := D.keep (key i).1.val
  threshold i a ha hi := by
    rw [G.pair_eq i a ha hi]
    have hh : kernel H.μ (G.slots.view i) a = kernel H.μ (H.info (key i).1.val) a :=
      Stop.row (launch H (key i).1) a
    rw [hh]
    exact G.cheap _ (key i).1.isLt a ha _ hi
  distinct i := by
    unfold pair
    split
    · assumption
    · exact G.different
  fresh a ha _ hi _ hj :=
    G.unique a ha (mem_filter.mp hi).2 (mem_filter.mp hj).2
  label := G.label
  identified a ha i hi := by
    rw [G.pair_eq i a ha hi]
    exact G.identified retreat (key i).1.isLt ha hi
  covered := G.covered V

theorem charged (a : Ω) (ha : 0 < H.μ.p a) (t : ℕ) (ht : t < N) (hk : D.keep t a)
    (q : L × L) (he : G.move t a = some q) (hh : FilterEpoch.split X q a) :
    ∃ i, (G.merges V retreat).slot.active i a ∧ (G.merges V retreat).erased i a := by
  let i := Fintype.equivFin (CrossKey L N) (⟨t,ht⟩, q)
  have hi : key i = (⟨t, ht⟩, q) := Equiv.symm_apply_apply _ _
  have hs : G.slots.active i a := by
    change G.move _ _ = some _
    rwa [hi]
  refine ⟨i, hs, ?_⟩
  change D.keep (key i).1.val a ∧ FilterEpoch.split X (G.pair i) a
  rw [G.pair_eq i a ha hs, hi]
  exact ⟨hk, hh⟩

end

noncomputable section

variable {L Ω T ε : Type} [Fintype L] [Fintype Ω]
    {n N : ℕ} {H : History Ω T} {X : L → Ω → Bool}
    {birth : Stop H} {a : Ω} {ha : 0 < H.μ.p a} {s : Scale}
    {erase : ε → Ω → Option ℕ} {e : ε} {initial : Ω → Prop}
    {D : Timeline (branch birth ha) X n}

/-- A rejection is reported at its own boundary. Only actual changes
of the flag require a cause, so repeated rejections cost nothing. -/
theorem rules (G : Moves D N s) (V : Legal D N (fun x => erase e x ≠ none))
    (hk : D.keep = unremoved erase e)
    (hn : ∀ x, 0 < (startLaw birth ha).p x → ∀ j, erase e x = some j → j ≤ N)
    (h₀ : ∀ x, 0 < (startLaw birth ha).p x → ¬D.keep 0 x → initial x)
    (hs : ∀ t < N, ∀ x, 0 < (startLaw birth ha).p x → D.keep t x → ¬D.keep (t+1) x →
      initial x ∨ (∃ q, G.move t x = some q ∧ FilterEpoch.split X q x) ∨
        D.awake t x ∧ ¬within X s (D.frame (t+1) x) x) :
    ∃ M : Merges (toCover V) (CrossId L N) s, Rules V M initial := by
  have hr : ∀ x t j, t ≤ j → D.keep j x → D.keep t x := by
    rw [hk]
    exact fun _ _ _ h hi k hk' => hi k (hk'.trans h)
  refine ⟨G.merges V hr, hk, ?_⟩
  intro x hx j he
  have hdel : ¬D.keep j x := by
    rw [hk]
    exact fun h => h j le_rfl he
  cases j with
  | zero => exact .inl (h₀ x hx hdel)
  | succ t =>
    have ht := hn x hx (t+1) he
    have hprev : D.keep t x := by
      rw [hk]
      intro j hj h
      exact (Nat.ne_of_lt (Nat.lt_succ_of_le hj)) (Option.some.inj (h.symm.trans he))
    rcases hs t ht x hx hprev hdel with h | ⟨q,hq,hh⟩ | h
    · exact .inl h
    · exact .inr (.inl (G.charged V hr x hx t ht hprev q hq hh))
    · exact .inr (.inr ⟨t, ht, rfl, h⟩)

end
end SFM.FilterSweep.Moves
