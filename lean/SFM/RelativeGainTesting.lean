module
public import SFM.RelativeGainCharged
public import SFM.RelativeGainProposal
public import SFM.RelativeGainRemembered

/-!
# Installing a profitable observation batch in a work state

A test carries its own finite time and query certificates. It does not
restart the epoch or discard an old exclusion. The host chooses the new
local record only after seeing the actual word. It may mark a completed
sweep independently of whether the selected batch was a slab test.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget Movement RestrictionAudit InformationCost
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι B : Type} [Fintype ι] [Fintype B]
    {H : Ground n → Type} {M : FiniteMenu.Global n}
    {s : Scale} {π : Input n ι} {u : Node T ι H} {D : Task T ι H}
    {g : Ground n} {d : H g}
    (e : TrialAt M π.sample B s u)
    (b : ℕ) (E : Epoch g ι)
    (k : Tape M.I B → State ι (SetAt n) (Tape M.I B) → H g)
    (mark sweep : Prop)

def testAgain : Proposal T ι B H M.observation :=
  Proposal.testing e (fun l v =>
    { u.data with posted := posted u + e.charge
                  stage := if posted u + e.charge < s.p 63999968
                    then .work g b E (k l v) else .failed }) mark sweep

namespace testAgain
variable (l : Tape M.I B)
local notation "a₀" => (testAgain e b E k mark sweep)
local notation "v₀" => (Proposal.finish a₀ π u l)

theorem post : posted v₀ = posted u + e.charge := rfl

theorem branch : (v₀).data.stage = if posted u + e.charge < s.p 63999968
    then .work g b E (k l (e.plan.last (M.observation.exactProblem IsSubmodular) π.sample u l))
    else .failed := rfl

theorem paid (h : (a₀).supports π u l) :
    (v₀).paid.length ≤ u.paid.length + e.charge :=
  (e.install_bound (fun _ _ => u.data) l h.1 h.2).2.2

theorem passes (h : (a₀).supports π u l) : (a₀).plan.passes u l :=
  (e.install_bound (fun _ _ => u.data) l h.1 h.2).2.1

theorem continues (hs : u.data.stage = .work g b E d) :
    Continues (fun _ => (a₀).leaving) u v₀ := by
  have hh := branch e b E k mark sweep l
  split at hh
  · exact stay_work hs (fun h => h) hh (fun _ => id)
  · exact no_work _ _ _ fun _ _ _ _ he => by cases hh.symm.trans he

theorem remembered (hs : u.data.stage = .work g b E d) (hm : Remembered u) : Remembered v₀ :=
  hm.advance (continues e b E k mark sweep l hs)

theorem price (hs : u.data.stage = .work g b E d) : (a₀).price s u = e.charge := by
  have hb : ¬begins u := by simp [begins,hs]
  simp [Proposal.price,testAgain,Proposal.testing,billed,Movement.flag,hb]

theorem accepted (hc : Legal s π u) (hs : u.data.stage = .work g b E d)
    (ht : ¬ (countdown s (D.review s π).hn (D.review s π).rank).done u)
    (h : (a₀).supports π u l)
    (hrec : posted v₀ < s.p 63999968 → D.record v₀) :
    Accepted (D.review s π) s π u a₀ l := by
  refine charged_accept hc hs ht (fun h => h) (fun h => h) ?_ ?_ ?_ ?_ ?_ hrec
  · have hv := Nat.cast_le (α := ℝ) |>.mpr (paid e b E k mark sweep l h)
    rw [Nat.cast_add] at hv
    exact hv.trans (add_le_add_left hc.balance _)
  · rw [post]
    exact add_le_add_right (by exact_mod_cast e.one) _
  · rw [post,price e b E k mark sweep hs]
  · intro hp
    rw [post] at hp
    rw [branch,ite_eq_right hp.not_gt]
  · intro hp
    rw [post] at hp
    rw [branch,ite_eq_left hp]
    exact ⟨_,rfl⟩

theorem correct (hu : u.positive) (hc : Legal s π u) (hs : u.data.stage = .work g b E d)
    (ht : ¬ (countdown s (D.review s π).hn (D.review s π).rank).done u)
    (he : (testsAt M π.sample B s u hu).profitable s e)
    (hrec : ∀ l, (a₀).supports π u l →
      posted ((a₀).finish π u l) < s.p 63999968 → D.record ((a₀).finish π u l)) :
    Correct (D.review s π) s π u hu a₀ :=
  ⟨Proposal.testing_admissible e _ mark sweep hu ht he,
    fun l h => accepted e b E k mark sweep l hc hs ht h (hrec l h)⟩

end testAgain
end
end SFM.Prior.Control
