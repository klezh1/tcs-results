module

public import SFM.CenterUpdateHost
public import SFM.EpochCountsMarkHost

/-!
# Installing from the explicit greedy mark sheet

The large supports are computed from the current ledger. The marks are
the union prescribed by the four greedy matchings, previous marks, large
supports and zero classes. The comparison against the previous reset
only tests the stored probabilities, marks and large supports.
-/

@[expose] public section
namespace SFM.CenterUpdate.Host
open Finset Budget EpochCounts Movement Resample Information Ticks Ticks.History
open scoped Classical
noncomputable section

variable {V L Ω K : Type*} {s : Scale} {n : ℕ}

/-- A fixed bit is never an endpoint of a recorded ordinary match. -/
def Avoids (P : Ledger L K) (i : L) := ∀ k, ∀ p ∈ P k, ¬p.endpoint i

theorem avoids_empty (i : L) : Avoids (Ledger.empty : Ledger L K) i :=
  fun _ _ h => (notMem_empty _ h).elim

theorem Avoids.next {P : Ledger L K} {i : L} (hp : Avoids P i)
    (r : K → ℝ) (t : ℕ) (b : Option (Launch L)) (y : Readout L)
    (hb : ∀ z, b = some z → i ∉ z.active) :
    Avoids (P.after s r t b y) i := by
  cases b with
  | none => exact hp
  | some z =>
    intro k p h hh
    have h₀ := (Selection.possible (P k) (z.batch s (r k) t y)).choose_spec
    rcases mem_union.mp (h₀.2.1 h) with h' | h'
    · exact hp k p h' hh
    obtain ⟨⟨x,y⟩,hx,rfl⟩ := mem_image.mp h'
    obtain ⟨ha,hc⟩ := mem_product.mp (mem_filter.mp hx).1
    change i = x ∨ i = y at hh
    rcases hh with rfl | rfl
    · exact hb z rfl ha
    · exact hb z rfl hc

namespace Epoch
variable [Fintype V] [Fintype L] [Fintype Ω] {E : Epoch s n V L Ω}

namespace Row
variable (R : E.Row)

/-- The concrete input for the mark-generating matchings. -/
def host (Q : Marking.Sheet L) : Marking.Host s E.B E.X E.μ R.ν R.G :=
  ⟨E.birth,R.t,Q,R.half,E.low,E.high,E.separated,R.mass⟩

def large := univ.filter fun i =>
  ∃ k, s.p (-960000) < E.D.radius k ∧ i ∈ R.stack.support k R.t

def marks (Q : Marking.Sheet L) (old : Finset V) := (R.host Q).labels old R.large

theorem avoids (hh : E.B.hi ∉ E.B.free) (hp : Avoids R.P (E.B.label E.B.hi)) :
    Avoids (E.B.after E.X E.μ R.ν E.D R.P E.birth R.t) (E.B.label E.B.hi) := by
  refine hp.next _ _ _ _ ?_
  intro z he
  cases he
  intro hm
  obtain ⟨i,hi,h⟩ := mem_map.mp hm
  exact hh (E.B.label.injective h ▸ hi)

theorem free_lo : E.B.lo ∉ R.large := by
  intro h
  obtain ⟨k,_,hk⟩ := (mem_filter.mp h).2
  exact ((E.B.member _ _ _ _ _).mp hk).1 rfl

theorem free_hi (hh : E.B.hi ∉ E.B.free) (hp : Avoids R.P (E.B.label E.B.hi)) :
    E.B.hi ∉ R.large := by
  intro h
  obtain ⟨k,_,hk⟩ := (mem_filter.mp h).2
  have hi := ((E.B.member _ _ _ _ _).mp hk).2
  obtain ⟨l,_,p,hle,_,_,he⟩ := (Ledger.mem_support _ _ _ _ _ _).mp hi
  exact R.avoids hh hp l p hle he

theorem marked_support (Q : Marking.Sheet L) (old : Finset V)
    (hh : E.B.hi ∉ E.B.free) (hp : Avoids R.P (E.B.label E.B.hi)) :
    ∀ k, s.p (-960000) < E.D.radius k → R.stack.support k R.t ⊆ R.marks Q old :=
  fun k hk _ hi => (R.host Q).includes old _ R.free_lo (R.free_hi hh hp)
    (mem_filter.mpr ⟨mem_univ _,k,hk,hi⟩)

theorem rep_unchanged (Q : Marking.Sheet L) (old : Finset V) :
    ∀ i ∉ R.marks Q old, R.visit.rep E.order i = i :=
  rep_free R.ends ((R.host Q).single old R.large)

theorem fixed_off (Q : Marking.Sheet L) (old : Finset V) :
    E.first.Off R.visit (R.marks Q old) (s.p (-960000)) := (R.host Q).off old R.large

theorem persists (Q Q' : Marking.Sheet L) (old : Finset V) (T : E.Row) :
    R.marks Q old ⊆ T.marks Q' (R.marks Q old) :=
  (T.host Q').persists _ _ ((R.host Q).lo _ _) ((R.host Q).hi _ _)

/-- There is no extra analytic compatibility check at installation. -/
theorem watch (T : E.Row) (Q Q' : Marking.Sheet L) (old old' : Finset V)
    (hh : E.B.hi ∉ E.B.free) (hp : Avoids T.P (E.B.label E.B.hi))
    (hm : R.marks Q old = T.marks Q' old')
    (hs : ∀ k, s.p (-960000) < E.D.radius k → R.stack.support k R.t = T.stack.support k T.t)
    (hw : R.visit.Stored T.visit (s.p (-960000))) :
    E.Watch R T (T.marks Q' old') :=
  ⟨(T.host Q').lo _ _,(T.host Q').hi _ _,T.marked_support Q' old' hh hp,hs,
    hm ▸ R.fixed_off Q old,T.fixed_off Q' old',hw⟩

theorem stored_self : R.visit.Stored R.visit (s.p (-960000)) := by
  constructor
  · intro i j
    rw [sub_self,abs_zero]
    exact mul_nonneg (s.nn _) (gap_nonneg _ _ _ R.ν.nonneg)
  · intro i j _
    rw [sub_self,abs_zero]
    exact mul_nonneg (s.nn _) (gap_nonneg _ _ _ R.ν.nonneg)

theorem initial_watch (Q : Marking.Sheet L) (old : Finset V)
    (hh : E.B.hi ∉ E.B.free) (hp : Avoids R.P (E.B.label E.B.hi)) :
    E.Watch R R (R.marks Q old) :=
  R.watch R Q Q old old hh hp rfl (fun _ _ => rfl) R.stored_self

end Row
end Epoch
end
end SFM.CenterUpdate.Host
