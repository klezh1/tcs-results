module
public import SFM.EpochCountsHost

/-!
# Persistent marking on ordinary and retained row readouts

We may keep the two greedy matchings independently, even when a label
is already marked for a different reason. This preserves the matching
bound for each test and still meets every failing edge. A comparison
against a fixed bit uses only the real label as a matching endpoint.
-/

@[expose] public section
namespace SFM.EpochCounts.Marking
open Finset Movement Resample Information Ticks Ticks.History Budget CenterUpdate
open scoped Classical
noncomputable section

variable {Ω T L E : Type*} [Fintype Ω] {H : History Ω T} {N n : ℕ}
   {U : Schedule H L E N} {X : L → Ω → Bool} {z : Bool → L} {s : Scale}

/-- After a rejected row is first erased it cannot return in this epoch. -/
def kept (erase : E → Ω → Option ℕ) (e : E) (t : ℕ) (x : Ω) :=
  ∀ j, erase e x = some j → t < j

omit [Fintype Ω] in
theorem nested {erase : E → Ω → Option ℕ} {e : E} {t t' : ℕ} {x : Ω}
    (h : t ≤ t') (hk : kept erase e t' x) : kept erase e t x :=
  fun _ hj => h.trans_lt (hk _ hj)

omit [Fintype Ω] in
theorem erased {erase : E → Ω → Option ℕ} {e : E} {t : ℕ} {x : Ω}
    (hk : ¬kept erase e t x) : erase e x ≠ none :=
  fun h => hk (fun j hj => by rw [h] at hj; contradiction)

inductive Test where
  | drift
  | missing (pin : Option Bool)

/-- The receipt (i,i) compares i to the named fixed bit. -/
def target (z : Bool → L) (pin : Option Bool) (j : L) := pin.elim j z

def Test.allowed (U : Finset L) (i j : L) : Test → Prop
  | .drift | .missing none => i ∈ U ∧ j ∈ U ∧ i ≠ j
  | .missing (some _) => i ∈ U ∧ j = i

structure Reading (L : Type*) where
  now : Readout L
  joint : L → L → ℝ

def reading (X : L → Ω → Bool) (w : Ω → ℝ) (G : Ω → Prop) : Reading L :=
  ⟨Readout.raw X w,fun i j => gap G (X i) (X j) w⟩

def Test.fails (s : Scale) (z : Bool → L) (x : Readout L) (y : Reading L) (i j : L) :
    Test → Prop
  | .drift => s.p (-32000032) ≤ x.d i j ∧
      s.p (-960000) * x.d i j < |(y.now.p i - y.now.p j) - (x.p i - x.p j)|
  | .missing pin =>
      let k := target z pin j
      s.p (-32000032) ≤ x.d i k ∧ s.p (-960000) * x.d i k < y.now.d i k - y.joint i k

def batch (s : Scale) (z : Bool → L) (B : Launch L) (y : Reading L)
    (t : ℕ) (m : Test) : Finset (MatchedPair L) :=
  (((B.active ×ˢ B.active).filter fun p => m.allowed B.active p.1 p.2 ∧
    m.fails s z B.first y p.1 p.2).image fun p => ⟨p.1,p.2,B.time,t⟩)

theorem endpoints {V : Finset L} {i j : L} {m : Test} (h : m.allowed V i j) :
    i ∈ V ∧ j ∈ V := by
  rcases m with _|(_|b)
  · exact ⟨h.1,h.2.1⟩
  · exact ⟨h.1,h.2.1⟩
  · exact ⟨h.1,h.2.symm ▸ h.1⟩

/-- Time within an epoch when its final retention update is complete
and the marking rule is enabled. A stopped or interrupted graph sweep
need not have a matching visit. -/
structure Program (U : Schedule H L E N) where
  awake : E → ℕ → Ω → Prop
  known : ∀ e t a b, H.info t a = H.info t b → (awake e t a ↔ awake e t b)
  when_on : ∀ e t a, awake e t a → (U.born e).time a ≤ t ∧ t ≤ (U.finish e).time a
  erase : E → Ω → Option ℕ

namespace Program
variable (P : Program U) (s : Scale) (X : L → Ω → Bool) (z : Bool → L)

def row (e : E) (t : ℕ) (a : Ω) :=
  reading X (kernel H.μ (H.info t) a) (kept P.erase e t)

def offers (e : E) (m : Test) : Selection.Offers H L where
  batch t a := if P.awake e t a then
    batch s z (U.notice X a e) (P.row X e t a) t m else ∅
  time t a p hp := by
    split at hp
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hp
      rfl
    · contradiction
  known t a b he := by
    rw [P.known e t a b he]
    by_cases h : P.awake e t b
    · have hb := (P.when_on _ _ _ h).1
      have hv : (U.born e).view b = (U.born e).view a := by
        rw [Stop.view,Stop.view,H.earlier hb he.symm,(U.born e).known _ _ _ he.symm hb]
      rw [Schedule.notice,Schedule.notice,Schedule.source,Schedule.source,
        U.public_labels _ _ _ hv,fiber_eq H.μ _ hv,
        show (U.born e).time b = (U.born e).time a from congrArg Prod.fst hv,
        row,row,fiber_eq H.μ _ he]
    · rw [ite_eq_right h,ite_eq_right h]

def selected (e : E) (m : Test) (a : Ω) := (P.offers s X z e m).final N a

/-- A chosen edge is permanently archived under the same public birth. -/
theorem receipt {e : E} {m : Test} {a : Ω} {p : MatchedPair L}
    (h : p ∈ P.selected s X z e m a) :
    P.awake e p.chosen a ∧ p.birth = (U.born e).time a ∧
    m.allowed (U.active e a) p.left p.right ∧
    m.fails s z (Readout.raw X (U.source e a)) (P.row X e p.chosen a) p.left p.right := by
  have hp := ((P.offers s X z e m).offered h).2.1
  rw [offers] at hp
  dsimp only at hp
  split at hp
  · next ha =>
    obtain ⟨i,hi,he⟩ := mem_image.mp hp
    refine ⟨ha,(congrArg MatchedPair.birth he).symm,?_⟩
    have h₁ : i.1 = p.left := congrArg MatchedPair.left he
    have h₂ : i.2 = p.right := congrArg MatchedPair.right he
    rw [← h₁,← h₂]
    exact (mem_filter.mp hi).2
  · contradiction

theorem covers {e : E} {m : Test} {a : Ω} {i j : L} {t : ℕ}
    (h : P.awake e t a) (hi : m.allowed (U.active e a) i j)
    (hf : m.fails s z (Readout.raw X (U.source e a)) (P.row X e t a) i j) :
    ∃ p ∈ P.selected s X z e m a, p.chosen ≤ t ∧ (p.endpoint i ∨ p.endpoint j) := by
  let q : MatchedPair L := ⟨i,j,(U.born e).time a,t⟩
  have hp : q ∈ (P.offers s X z e m).batch t a := by
    rw [offers]
    dsimp only
    rw [ite_eq_left h]
    exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr (endpoints hi),hi,hf⟩,rfl⟩
  have ht := (P.when_on _ _ _ h).2.trans (U.intervals.last _ _)
  obtain ⟨p,hp,hu,_,x,hx,hy⟩ := (P.offers s X z e m).hit ht hp
  refine ⟨p,hp,hu,?_⟩
  change x = i ∨ x = j at hx
  rcases hx with rfl|rfl
  · exact Or.inl hy
  · exact Or.inr hy

theorem chosen_eq {e : E} {m : Test} {a : Ω} {p q : MatchedPair L}
    (hp : p ∈ P.selected s X z e m a) (hq : q ∈ P.selected s X z e m a)
    {i : L} (hi : p.endpoint i) (hj : q.endpoint i) : p = q :=
  (P.offers s X z e m).compatible a (N+1) _ hp _ hq
    ((P.receipt s X z hp).2.1.trans (P.receipt s X z hq).2.1.symm) i hi hj

end Program
end
end SFM.EpochCounts.Marking
