module

public import SFM.EpochCountsTrace
public import SFM.EpochCountsRestart

/-!
# Extracting the closing visit of every epoch except the last

We read a successful path up to the next birth. Its positive dimension
rules out a previous terminal failure. Earlier batches on this path
either carry the same work state or give a certified exit. This argument
does not require the existence of a future birth on any other path.
-/

@[expose] public section
namespace SFM.Prior.Control.Program
open Finset Budget Movement Resample RestrictionAudit InformationCost Information
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι I J B : Type} [Fintype ι] [Fintype I] [Fintype B]
  {H : Ground n → Type} {s : Scale} {D : Grid s n} {ρ : Access D ι H}
  {M : Kernels.Menu (SetAt n) I J}
  {F : Program T ι B H M} {A : Review T ι H} {π : Input n ι}
  {a : Point ι (Reply I) B T} {t j k : ℕ} {u r : Node T ι H}
  {g : Ground n} {b : ℕ} {E : Epoch g ι} {d : H g}

theorem Busy.excludes (hb : F.Busy π a j k) (w : F.Here π a t u)
    (h : j < t) (ht : t < k) : False := by
  obtain ⟨p,hp⟩ := hb _ h ht
  rw [show read (P M) (F.run π) π t a = _ from w.state] at hp
  cases hp

theorem same_time (w : F.Here π a t u) (w' : F.Here π a t r) : u = r :=
  Macro.start_inj (w.state.symm.trans w'.state)

omit [Fintype ι] in
theorem check_iff (u : Node T ι H) :
    check u ↔ ∃ g b E d, u.data.stage = .work g b E d := by
  unfold check
  cases u.data.stage <;> simp

def Released (F : Program T ι B H M) (π : Input n ι) (ρ : Access D ι H)
    (a : Point ι (Reply I) B T) (b : ℕ) :=
  ∃ t r, ∃ w : F.Here π a t r, ∃ g E d, r.data.stage = .work g b E d ∧
    0 < dimension r ∧ (F r).leaving ∧ ((F r).permanent ∨
      (ρ g d).breaks (target π) b t (r.rows w.positive) E (F r).marking)

/-- The ordinal consumed by a permanent move is the dimension just
before that move. It can therefore be recorded on the exit date. -/
def gone (F : Program T ι B H M) (π : Input n ι) (a : Point ι (Reply I) B T) (t : ℕ) :=
  (univ : Finset (Fin n)).filter fun i => ∃ j ≤ t, ∃ r,
    F.Here π a j r ∧ (F r).permanent ∧ dimension r = i.val + 1

theorem growing (F : Program T ι B H M) (π : Input n ι) (a : Point ι (Reply I) B T) :
    Monotone (F.gone π a) := by
  intro j k hjk i hi
  obtain ⟨l,hl,h⟩ := (mem_filter.mp hi).2
  exact mem_filter.mpr ⟨mem_univ _,l,hl.trans hjk,h⟩

namespace Valid
variable (v : F.Valid A s π)
include v

theorem decrease (w : F.Here π a t u) (p : F.Here π a k r) (ht : t < k) :
    dimension r + (if (F u).permanent then 1 else 0) ≤ dimension u := by
  refine trace (fun j r => t < j →
    dimension r + (if (F u).permanent then 1 else 0) ≤ dimension u)
    (fun h => (Nat.not_lt_zero _ h).elim) ?_ p ht
  intro j hj r hr ih l hl hb _ h
  have hd := ((v.offer j hj r (v.at_node hr) hr.positive).after _ hl).dimension_le
  rcases lt_trichotomy t j with h'|h'|h'
  · exact (Nat.add_le_add_right ((Nat.le_add_right _ _).trans hd) _).trans (ih h')
  · subst j
    obtain rfl := same_time w hr
    exact hd
  · exact (hb.excludes w h' h).elim

theorem consumed (w : F.Here π a t u) (he : u.data.stage = .work g b E d)
    (hd : 0 < dimension u) (hp : (F u).permanent) :
    ∃ i, i ∉ F.gone π a b ∧ i ∈ F.gone π a t := by
  have ht : b < t := (v.ordered.path w he).1
  have hu : dimension u ≤ n := by rw [dimension,he]; exact g.size_le
  let i : Fin n := ⟨dimension u - 1,by omega⟩
  have hi : dimension u = i.val + 1 := (Nat.sub_add_cancel hd).symm
  refine ⟨i,?_,mem_filter.mpr ⟨mem_univ _,t,le_rfl,u,w,hp,hi⟩⟩
  intro hx
  obtain ⟨j,hj,r,hr,hp',he'⟩ := (mem_filter.mp hx).2
  have h := v.decrease hr w (hj.trans_lt ht)
  rw [ite_eq_left hp',he',hi] at h
  omega

theorem release (hr : F.Restarts A π ρ)
    (w : F.Here π a b u) (h : u.data.stage = .setup g)
    (p : F.Here π a k r) (ht : b < k) (hd : 0 < dimension r) :
    (∃ E d, r.data.stage = .work g b E d) ∨ F.Released π ρ a b := by
  refine trace (fun j r => b < j → 0 < dimension r →
    (∃ E d, r.data.stage = .work g b E d) ∨ F.Released π ρ a b)
    (fun h => (Nat.not_lt_zero _ h).elim) ?_ p ht hd
  intro j hj r hw ih l hl hb _ hlt hdim
  have hq := (v.offer j hj r (v.at_node hw) hw.positive).after l hl
  have hp : 0 < dimension r :=
    hdim.trans_le ((Nat.le_add_right _ _).trans hq.dimension_le)
  have old : (r.data.stage = .setup g ∧ b = r.data.past.time) ∨
      (∃ E d, r.data.stage = .work g b E d) ∨ F.Released π ρ a b := by
    rcases lt_trichotomy b j with h'|h'|h'
    · exact Or.inr (ih h' hp)
    · subst j
      obtain rfl := same_time w hw
      exact Or.inl ⟨h,(v.ordered.time w).symm⟩
    · exact (hb.excludes w h' hlt).elim
  rcases old with ho|ho|ho
  · have he : enabled r := by simp [enabled,ho.1]
    rcases hr j hj r (v.at_node hw) hw.positive l hl he hdim with hv|⟨_,g',b',E',d',hs,_⟩
    · obtain ⟨g',b',E',d',hh⟩ := (check_iff _).mp hv
      rcases (hq.nested _ _ _ _ hh).2 with ⟨hh',hb'⟩|⟨_,_,hh',_⟩
      · cases ho.1.symm.trans hh'
        rw [← ho.2] at hb'
        subst b'
        exact Or.inl ⟨_,_,hh⟩
      · cases ho.1.symm.trans hh'
    · cases ho.1.symm.trans hs
  · obtain ⟨E,d,ho⟩ := ho
    have he : enabled r := by simp [enabled,ho]
    rcases hr j hj r (v.at_node hw) hw.positive l hl he hdim with hv|⟨hv,g',b',E',d',hs,hh⟩
    · obtain ⟨g',b',E',d',hh⟩ := (check_iff _).mp hv
      rcases (hq.nested _ _ _ _ hh).2 with ⟨hh',_⟩|⟨_,_,hh',_⟩
      · cases ho.symm.trans hh'
      · cases ho.symm.trans hh'
        exact Or.inl ⟨_,_,hh⟩
    · cases ho.symm.trans hs
      rw [v.ordered.time hw] at hh
      exact Or.inr ⟨j,r,hw,g,E,d,ho,hp,hv,hh⟩
  · exact Or.inr ho

end Valid
end
end SFM.Prior.Control.Program
