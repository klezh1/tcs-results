module

public import SFM.InformationCost

/-!
# Public epoch stops

A slot names the current epoch at selected visits, with no name needed
between visits. The first named slot starts that epoch. It ends at an
explicit public close, another epoch's named slot, or the observation
horizon. A missing epoch has an empty interval at the horizon.
-/

@[expose] public section
namespace SFM.InformationCost
open Finset Information Ticks
open scoped Classical
noncomputable section

variable {Ω U ε : Type*} [Fintype Ω] {H : History Ω U}

structure EpochClock (H : History Ω U) (ε : Type*) where
  slot : ℕ → Ω → Option ε
  close : ℕ → Ω → Prop
  slot_known : ∀ t a b, H.info t a = H.info t b → slot t a = slot t b
  close_known : ∀ t a b, H.info t a = H.info t b → (close t a ↔ close t b)

namespace EpochClock

def first (D : ℕ → Ω → Prop)
    (h : ∀ a, ∃ t, D t a)
    (hp : ∀ t a b, H.info t a = H.info t b → D t a → D t b) : Stop H where
  time a := Nat.find (h a)
  known := by
    intro t a b he ha
    have hb := Nat.find_min' (h b)
      (hp _ a b (H.earlier ha he) (Nat.find_spec (h a)))
    exact le_antisymm (Nat.find_min' (h a)
      (hp _ b a (H.earlier (hb.trans ha) he.symm) (Nat.find_spec (h b)))) hb

theorem first_spec (D : ℕ → Ω → Prop) (h : ∀ a, ∃ t, D t a)
    (hp : ∀ t a b, H.info t a = H.info t b → D t a → D t b) (a : Ω) :
    D ((first D h hp).time a) a := Nat.find_spec (h a)

theorem first_le (D : ℕ → Ω → Prop) (h : ∀ a, ∃ t, D t a)
    (hp : ∀ t a b, H.info t a = H.info t b → D t a → D t b)
    {a : Ω} {t : ℕ} (ht : D t a) : (first D h hp).time a ≤ t :=
  Nat.find_min' (h a) ht

variable (K : EpochClock H ε) (T : ℕ) (e : ε)

def entry : Stop H :=
  first (fun t a => K.slot t a = some e ∨ t = T) (fun _ => ⟨T,.inr rfl⟩)
    (fun t a b he => by rw [K.slot_known t a b he]; exact id)

theorem entry_spec (a : Ω) :
    K.slot ((K.entry T e).time a) a = some e ∨ (K.entry T e).time a = T :=
  first_spec (H := H) (fun t a => K.slot t a = some e ∨ t = T)
    (fun _ => ⟨T,.inr rfl⟩) (fun t a b he => by rw [K.slot_known t a b he]; exact id) a

theorem entry_le (a : Ω) : (K.entry T e).time a ≤ T := by
  unfold entry
  apply first_le
  exact .inr rfl

theorem enters {t : ℕ} {a : Ω} (h : K.slot t a = some e) :
    (K.entry T e).time a ≤ t := by
  unfold entry
  apply first_le
  exact .inl h

def begun (a : Ω) : Prop := K.slot ((K.entry T e).time a) a = some e

theorem begun_iff (a : Ω) : K.begun T e a ↔ ∃ t, t ≤ T ∧ K.slot t a = some e := by
  constructor
  · intro h
    exact ⟨_,K.entry_le T e a,h⟩
  · rintro ⟨t,ht,h⟩
    rcases K.entry_spec T e a with ha | ha
    · exact ha
    · have he := K.enters T e h
      rw [begun, show (K.entry T e).time a = t by omega]
      exact h

theorem begun_known {a b : Ω} (h : (K.entry T e).view a = (K.entry T e).view b) :
    K.begun T e a ↔ K.begun T e b := by
  have ht : (K.entry T e).time a = (K.entry T e).time b := congrArg Prod.fst h
  rw [begun, begun, ht, K.slot_known _ _ _ ((K.entry T e).view_sound h)]

def endAt (t : ℕ) (a : Ω) : Prop :=
  (K.entry T e).time a ≤ t ∧
    (K.close t a ∨ (∃ f, K.slot t a = some f ∧ f ≠ e) ∨ t = T)

theorem due (a : Ω) : K.endAt T e T a := ⟨K.entry_le T e a,.inr (.inr rfl)⟩

def exit : Stop H :=
  first (K.endAt T e) (fun a => ⟨T,K.due T e a⟩) (by
    intro t a b he h
    rwa [endAt, ← (K.entry T e).known t a b he h.1, ← K.close_known t a b he,
      ← K.slot_known t a b he])

theorem exit_spec (a : Ω) : K.endAt T e ((K.exit T e).time a) a := by
  unfold exit
  apply first_spec

theorem exit_le {t : ℕ} {a : Ω} (h : K.endAt T e t a) :
    (K.exit T e).time a ≤ t := by
  unfold exit
  apply first_le
  exact h

theorem horizon (a : Ω) : (K.exit T e).time a ≤ T := K.exit_le T e (K.due T e a)

theorem after (a : Ω) : (K.entry T e).time a ≤ (K.exit T e).time a :=
  (K.exit_spec T e a).1

theorem unique {t : ℕ} {a : Ω} {f : ε} (h : (K.entry T e).active (K.exit T e) t a)
    (h' : (K.entry T f).active (K.exit T f) t a) (he : (K.entry T e).time a ≤
      (K.entry T f).time a) : e = f := by
  by_contra hn
  have hf : K.slot ((K.entry T f).time a) a = some f :=
    (K.entry_spec T f a).resolve_right (h'.1.trans_lt (h'.2.trans_le (K.horizon T f a))).ne
  exact h.2.not_ge ((K.exit_le T e ⟨he,.inr (.inl ⟨f,hf,Ne.symm hn⟩)⟩).trans h'.1)

theorem intervals : Intervals T (K.entry T) (K.exit T) := by
  refine ⟨K.after T, K.horizon T, ?_⟩
  intro t a i j hi hj
  rcases le_total ((K.entry T i).time a) ((K.entry T j).time a) with h | h
  · exact K.unique T i hi hj h
  · exact (K.unique T j hj hi h).symm

theorem before_exit {t : ℕ} {a : Ω} (ht : t ≤ T)
    (h : ∀ j, (K.entry T e).time a ≤ j → j < t →
      ¬K.close j a ∧ ∀ f, K.slot j a = some f → f = e) :
    t ≤ (K.exit T e).time a := by
  by_contra! h'
  obtain ⟨hu,hx⟩ := K.exit_spec T e a
  obtain ⟨hc,hs⟩ := h _ hu h'
  rcases hx with h₁ | ⟨f,hf,hn⟩ | h₂
  · contradiction
  · exact hn (hs _ hf)
  · omega

theorem start_at {t : ℕ} {a : Ω} (h : K.slot t a = some e) (ht : t ≤ T)
    (hprev : ∀ j, j < t → K.slot j a ≠ some e) :
    (K.entry T e).time a = t := by
  refine le_antisymm (K.enters T e h) (le_of_not_gt fun he => ?_)
  exact hprev _ he ((K.entry_spec T e a).resolve_right (he.trans_le ht).ne)

end EpochClock
end
end SFM.InformationCost
