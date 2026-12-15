module

public import SFM.InformationCostStarts

/-!
# First slab decision for an epoch

Every visit, including unsuccessful searches for a quiet visit, belongs
to the ordinary law. If the epoch dies first, the stopping time is the
horizon and this stage causes no loss.
-/

@[expose] public section
namespace SFM.InformationCost.Source
open Finset Prior Resample Movement Ticks Information
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y ι B σ τ ε : Type} {S : List Q → Type}
    [Fintype B] [Fintype ι] [Fintype R]
    (D : Source ι Q σ ε) (P : Kernels.Problem Ω Code Q A R Y S)
    (M : Macro ι Q R Y B σ τ S) (π : Kernels.Law Ω ι) (z : σ) (T : ℕ)
    (enabled close quiet : State ι Q σ → Prop) (forecast : State ι Q σ → ι → Prop) (e : ε)

def birth := (D.clock P M π z T enabled close).entry T e

def began := (D.clock P M π z T enabled close).begun T e

theorem born {a : Point ι R B T} (ha : 0 < (M.history P π z T).μ.p a)
    (h : D.began P M π z T enabled close e a) :
    ∃ r, Macro.Ready P M π z T (D.birth P M π z T enabled close e) a r ∧
      enabled r ∧ D.owner r = e := by
  let t := (D.birth P M π z T enabled close e).time a
  let v := M.node P π z T t a
  change M.readAt P π z T none (D.ticket enabled) t a = some e at h
  change (match v.data with
    | .ready d => D.ticket enabled (repack v d)
    | .busy _ => none) = some e at h
  cases hd : v.data with
  | ready d =>
    refine ⟨repack v d,⟨ha,(D.clock P M π z T enabled close).entry_le T e a,?_⟩,?_⟩
    · change v = Macro.start (repack v d)
      unfold Macro.start repack
      dsimp only
      rw [← hd]
    · rw [hd] at h
      simp only [ticket] at h
      split at h
      · exact ⟨by assumption,Option.some.inj h⟩
      · cases h
  | busy _ => rw [hd] at h; cases h

def check (r : State ι Q σ) := enabled r ∧ D.owner r = e ∧ quiet r

def checked (t : ℕ) (a : Point ι R B T) : Prop :=
  t < T ∧ M.readAt P π z T False (D.check enabled quiet e) t a

theorem public_check (t : ℕ) (a b : Point ι R B T)
    (he : (M.history P π z T).info t a = (M.history P π z T).info t b) :
    D.checked P M π z T enabled quiet e t a ↔ D.checked P M π z T enabled quiet e t b :=
  and_congr Iff.rfl (iff_of_eq (M.read_known P π z T False _ t a b he))

def first : Stop (M.history P π z T) :=
  EpochClock.first (fun t a => D.checked P M π z T enabled quiet e t a ∨ t = T)
    (fun _ => ⟨T,.inr rfl⟩) (fun t a b he =>
      Or.imp (D.public_check P M π z T enabled quiet e t a b he).mp id)

theorem first_spec (a : Point ι R B T) :
    D.checked P M π z T enabled quiet e ((D.first P M π z T enabled quiet e).time a) a ∨
      (D.first P M π z T enabled quiet e).time a = T :=
  EpochClock.first_spec (H := M.history P π z T)
    (fun t a => D.checked P M π z T enabled quiet e t a ∨ t = T)
    (fun _ => ⟨T,.inr rfl⟩) (fun t a b he =>
      Or.imp (D.public_check P M π z T enabled quiet e t a b he).mp id) a

theorem first_bound (a : Point ι R B T) :
    (D.first P M π z T enabled quiet e).time a ≤ T :=
  (D.first_spec P M π z T enabled quiet e a).elim (fun h => h.1.le) Eq.le

omit [Fintype R] in
theorem checked_at {t : ℕ} {a : Point ι R B T}
    (h : D.checked P M π z T enabled quiet e t a) :
    ∃ r, M.node P π z T t a = Macro.start r ∧ D.check enabled quiet e r := by
  let v := M.node P π z T t a
  have hh := h.2
  change (match v.data with
    | .ready d => D.check enabled quiet e (repack v d)
    | .busy _ => False) at hh
  cases hd : v.data with
  | ready d =>
    refine ⟨repack v d, ?_, by rwa [hd] at hh⟩
    change v = Macro.start (repack v d)
    unfold Macro.start repack
    dsimp only
    rw [← hd]
  | busy _ => rw [hd] at hh; exact False.elim hh

theorem first_after (a : Point ι R B T) :
    (D.birth P M π z T enabled close e).time a ≤
      (D.first P M π z T enabled quiet e).time a := by
  rcases D.first_spec P M π z T enabled quiet e a with h | h
  · obtain ⟨r,hr,he,ho,_⟩ := D.checked_at P M π z T enabled quiet e h
    apply (D.clock P M π z T enabled close).enters T e
    change M.readAt P π z T none (D.ticket enabled) _ a = _
    rw [Macro.readAt,hr]
    exact (ite_eq_left he).trans (congrArg some ho)
  · rw [h]
    exact (D.clock P M π z T enabled close).entry_le T e a

/-- Forecast the deletion at the quiet decision, before the deletion
itself can change the registration log. -/
def initial_loss (a : Point ι R B T) : Prop :=
  let t := (D.first P M π z T enabled quiet e).time a
  D.checked P M π z T enabled quiet e t a ∧
    M.readAt P π z T (fun _ => False) forecast t a a.1

theorem initial_loss_at {t : ℕ} {a : Point ι R B T}
    (h : D.checked P M π z T enabled quiet e t a)
    (hfirst : ∀ j, j < t → ¬D.checked P M π z T enabled quiet e j a)
    (hr : M.readAt P π z T (fun _ => False) forecast t a a.1) :
    D.initial_loss P M π z T enabled quiet forecast e a := by
  have ht : (D.first P M π z T enabled quiet e).time a ≤ t := by
    unfold first
    apply EpochClock.first_le
    exact .inl h
  have hl := (D.first_spec P M π z T enabled quiet e a).resolve_right (ht.trans_lt h.1).ne
  have he := le_antisymm ht (le_of_not_gt (fun he => hfirst _ he hl))
  rw [initial_loss,he]
  exact ⟨h,hr⟩

end
end SFM.InformationCost.Source
