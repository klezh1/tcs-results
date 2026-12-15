module

public import SFM.EpochCountsCycles

/-!
# The latest marking visit on a work path

Repeated visits in one epoch recover the same birth law. Whenever two
of them are separated by other work, the saved latest visit at the
second one lies between them, including the earlier endpoint.
-/

@[expose] public section
namespace SFM.Prior.Control.Program
open Finset Budget Movement Resample RestrictionAudit InformationCost Information
open Ticks.History (matchingFactor)
open EpochCounts (Grid Slot decks)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι I J B : Type} [Fintype ι] [Fintype I] [Fintype B]
  {H : Ground n → Type} {s : Scale} {D : Grid s n} {ρ : Access D ι H}
  {M : Kernels.Menu (SetAt n) I J}
  {F : Program T ι B H M} {A : Review T ι H} {W : Task T ι H} {π : Input n ι}
  {a : Point ι (Reply I) B T} {t j k : ℕ} {u : Node T ι H}
  {g : Ground n} {b : ℕ} {E : Epoch g ι} {d : H g}

structure Posting (F : Program T ι B H M) (π : Input n ι) (a : Point ι (Reply I) B T)
    (g : Ground n) (b t : ℕ) where
  node : Node T ι H
  here : F.Here π a t node
  E : Epoch g ι
  d : H g
  stage : node.data.stage = .work g b E d
  mark : (F node).marking

namespace Posting

variable (P : F.Posting π a g b t) (Q : F.Posting π a g b j)

def register (ρ : Access D ι H) := ρ g P.d

def saved (ρ : Access D ι H) := (P.register ρ).visit t (P.node.rows P.here.positive) P.E

def paid (ρ : Access D ι H) (w : Slot D (Index g.size)) :=
  if (P.saved ρ).piece (target π) b w = MemoryAt.prior (target π) b (P.register ρ).latest w
  then ∅ else (P.saved ρ).piece (target π) b w

def resets (ρ : Access D ι H) := (P.saved ρ).reset (target π) b (P.register ρ).watch

theorem paid_mem {i : Index g.size} {w : Slot D (Index g.size)}
    (h : i ∈ P.paid ρ w) : i ∈ (P.saved ρ).piece (target π) b w ∧
      (P.saved ρ).piece (target π) b w ≠ MemoryAt.prior (target π) b (P.register ρ).latest w := by
  unfold paid at h
  split at h
  · simp at h
  · exact ⟨h,by assumption⟩

include P
theorem agreed {g' : Ground n} {b' : ℕ} (R : F.Posting π a g' b' t) :
    g = g' ∧ b = b' := by
  have he := P.stage
  rw [same_time P.here R.here] at he
  have h := Stage.work.inj (he.symm.trans R.stage)
  exact ⟨h.1,h.2.1⟩

theorem unique (R : F.Posting π a g b t) : P = R := by
  rcases P with ⟨u,w,E,d,he,hm⟩
  rcases R with ⟨u',w',E',d',he',hm'⟩
  obtain rfl := same_time w w'
  cases he.symm.trans he'
  rfl

variable (v : F.Valid A s π) (c : F.Records A π ρ)
include v

theorem later : b < t := (v.ordered.path P.here P.stage).1

theorem before : t < T := v.ordered.before P.here (by simp [enabled,P.stage])

theorem ground {g' : Ground n} (R : F.Posting π a g' b j) : g = g' := by
  obtain ⟨_,⟨r,hr,hs⟩,_⟩ := v.ordered.path P.here P.stage
  obtain ⟨_,⟨r',hr',hs'⟩,_⟩ := v.ordered.path R.here R.stage
  have he := Macro.start_inj (hr.symm.trans hr')
  rw [he] at hs
  cases hs.symm.trans hs'
  rfl

include c

theorem good : (P.saved ρ).Good (target π) b := v.good c P.here P.stage P.mark

theorem shared : (P.saved ρ).base.μ = (Q.saved ρ).base.μ := by
  obtain ⟨r,w,_,h⟩ := v.origin c P.here P.stage
  obtain ⟨r',w',_,h'⟩ := v.origin c Q.here Q.stage
  obtain rfl := same_time w w'
  exact h.trans h'.symm

theorem charge :
    (F P.node).installed ≤ ∑ w : Slot D (Index g.size) with D.radius w.1 ≤ s.p (-960000),
      ((P.paid ρ w).card : ℝ) := by
  have h := ((v.instructions P.here c (P.before v)).at_work P.stage P.mark).2.1
  rw [v.ordered.time P.here] at h
  refine h.trans_eq (sum_congr rfl fun w _ => ?_)
  change (if (P.saved ρ).piece (target π) b w =
    MemoryAt.prior (target π) b (P.register ρ).latest w then (0:ℝ) else _) = _
  unfold paid
  split <;> simp
  rfl

end Posting

namespace Valid

variable (v : F.Valid A s π) (c : F.Records A π ρ)
include v c

theorem recent (w : F.Here π a t u) (he : u.data.stage = .work g b E d)
    (P : F.Posting π a g b j) (h : j < t) :
    ∃ i, j ≤ i ∧ i < t ∧ ∃ Q : F.Posting π a g b i, (ρ g d).latest = some (Q.saved ρ) := by
  refine v.chain c (fun t g b R => ∀ j, ∀ _ : F.Posting π a g b j, j < t →
      ∃ i, j ≤ i ∧ i < t ∧ ∃ Q : F.Posting π a g b i, R.latest = some (Q.saved ρ))
    ?_ ?_ w he j P h
  · intro _ _ _ _ _ _ _ _ hb _ U h
    exact (hb.excludes U.here (U.later v) h).elim
  · intro t r w g b E d he ih k ht _ hb j U hj
    have hle : j ≤ t := le_of_not_gt fun h => hb.excludes U.here h hj
    by_cases hm : (F r).marking
    · let Q : F.Posting π a g b t := ⟨r,w,E,d,he,hm⟩
      rw [Registers.after_mark _ _ _ _ _ _ hm (v.good c w he hm)]
      exact ⟨t,hle,ht,Q,rfl⟩
    · rw [Registers.after_plain _ _ _ _ _ _ hm]
      have hlt : j < t := lt_of_le_of_ne hle (by
        intro e
        subst t
        exact hm ((same_time U.here w) ▸ U.mark))
      obtain ⟨i,hi,hl,Q,hQ⟩ := ih j U hlt
      exact ⟨i,hi,hl.trans ht,Q,hQ⟩

end Valid
end
end SFM.Prior.Control.Program
