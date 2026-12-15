module
public import SFM.EpochCountsGround

/-!
# The local state used to build a support geometry

A name map embeds the present representatives into the fixed record
universe. Projection uses just that map and the ledger of already
selected pairs. Truncating a ledger at a later time preserves every
previous bundle, so the computation at launch is exactly the one
charged in the stopped-history estimates.
-/

@[expose] public section
namespace SFM.EpochCounts
open Finset Movement Resample Information Ticks Ticks.History Budget CenterUpdate
open scoped Classical
noncomputable section

variable {α L Ω T E : Type*} {n N : ℕ} {s : Scale} {D : Grid s n}

structure Names (α L : Type*) where
  label : α ↪ L
  lo : α
  hi : α
  free : Finset α
  included : ∀ i, i ≠ lo → i ≠ hi → i ∈ free

def Roster.names [Fintype Ω] {H : History Ω T} {U : Schedule H L E N}
    {X : L → Ω → Bool} {e : E} {a : Ω} (B : Roster U X e a α) : Names α L :=
  ⟨B.label,B.lo,B.hi,B.free,B.included⟩

def Ground.names (g : RestrictionAudit.Ground n) :
    Names (RestrictionAudit.Index g.size) (RestrictionAudit.Index n) :=
  ⟨Ground.embedding g,.inl false,.inl true,Ground.free g.size,
    fun i h₁ h₂ => mem_filter.mpr ⟨mem_univ i,h₁,h₂⟩⟩

namespace Names
variable (B : Names α L)

def launch (birth : ℕ) (x : Readout L) : Launch L :=
  ⟨birth,B.free.map B.label,x⟩

variable [Fintype α] [Fintype L]

/-- The fixed bit is kept out even on artificial initial records. -/
def stack (D : Grid s n) (P : Ledger L D.Radius) (birth : ℕ) : Stack D α where
  support k u := univ.filter fun i => i ≠ B.lo ∧ B.label i ∈ P.support D.radius k birth u
  grows k := by
    intro t u h i hi
    obtain ⟨_,hn,hx⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_univ _,hn,P.growing D.radius k birth h hx⟩
  nested j k hjk t := by
    intro i h
    obtain ⟨_,hn,hi⟩ := mem_filter.mp h
    obtain ⟨l,hl,p,hp,ht,hu,h⟩ := (P.mem_support _ _ _ _ _).mp hi
    exact mem_filter.mpr ⟨mem_univ _,hn,(P.mem_support _ _ _ _ _).mpr
      ⟨l,hjk.trans hl,p,hp,ht,hu,h⟩⟩
  exterior k t := ⟨B.lo,mem_compl.mpr fun h => (mem_filter.mp h).2.1 rfl⟩

theorem member (P : Ledger L D.Radius) (birth : ℕ) (i : α) (k : D.Radius) (t : ℕ) :
    i ∈ (B.stack D P birth).support k t ↔
      i ≠ B.lo ∧ B.label i ∈ P.support D.radius k birth t :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩

end Names

namespace Stack
variable [Fintype α] {S T : Stack D α} {t : ℕ}

theorem same_piece {Ω : Type*} [Fintype Ω] {u : Visit α Ω}
    (P : Decks D u) (hs : ∀ k, ∀ j ≤ t, S.support k j = T.support k j)
    (k : D.Radius) (v : Option (Part α n)) : S.piece P t k v = T.piece P t k v := by
  rcases v with _|⟨g,f,j⟩
  · rw [piece,piece,hs k _ le_rfl]
  · rw [piece,piece]
    exact congrArg (fun x : Finset α => if D.radius k ≤ s.p (-960000) then x else ∅)
      (Counter.from_past (C := (P k).counter (S.grows k) g f)
        (B := (P k).counter (T.grows k) g f) rfl (hs k) j)

theorem same_stored {Ω : Type*} [Fintype Ω] {u : Visit α Ω}
    (P : Decks D u) (hs : ∀ k, ∀ j ≤ t, S.support k j = T.support k j) :
    S.stored P t = T.stored P t := by
  unfold stored
  congr 1
  funext w
  rw [same_piece P hs]

end Stack

namespace Roster
variable [Fintype Ω] [Fintype α] [Fintype L] [Fintype E] {H : History Ω T}
  {U : Schedule H L E N} {X : L → Ω → Bool} {e : E} {a : Ω}
  (B : Roster U X e a α) (D : Grid s n) (hn : s.n = (n:ℝ))

def localStack (t : ℕ) :=
  B.names.stack D (U.archive X s D.radius (t+1) a) ((U.born e).time a)

theorem from_prefix {t : ℕ} (ht : t ≤ N) (k : D.Radius) (j : ℕ) (hj : j ≤ t) :
    (B.localStack D t).support k j = (B.stack D hn).support k j := by
  ext i
  rw [localStack,B.names.member,U.archive_support X D hn a t ht k _ j hj,B.mem]
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  intro he
  change i = B.lo at he
  exact B.fixed_outside D hn k j (he ▸ h)

theorem stored_from_prefix (ha : 0 < H.μ.p a) {t : ℕ} (ht : t ≤ N) :
    (B.localStack D t).stored (decks D (B.first ha)) t = B.supports ha D hn t :=
  Stack.same_stored _ (B.from_prefix D hn ht)

end Roster

namespace Ledger
variable {R : Type*} (P : Ledger L R)

def Valid (t : ℕ) :=
  ∀ k, Selection.Compatible (P k) ∧ ∀ p ∈ P k, p.chosen < t

theorem initial : (empty : Ledger L R).Valid 0 := by simp [Valid,empty,Selection.Compatible]

theorem next {t : ℕ} (h : P.Valid t) (s : Scale) (r : R → ℝ)
    (B : Option (Launch L)) (y : Readout L) : (P.after s r t B y).Valid (t+1) := by
  intro k
  rcases B with _ | b
  · exact ⟨(h k).1, fun p hp => Nat.lt_succ_of_lt ((h k).2 p hp)⟩
  · have h₀ := (Selection.possible (P k) (b.batch s (r k) t y)).choose_spec
    refine ⟨h₀.2.2.1 (h k).1,?_⟩
    intro p hp
    rcases mem_union.mp (h₀.2.1 hp) with hx|hx
    · exact Nat.lt_succ_of_lt ((h k).2 p hx)
    · obtain ⟨z,_,rfl⟩ := mem_image.mp hx
      exact Nat.lt_succ_self _

theorem valid_replay {L R Ω : Type} [Fintype Ω] (X : L → Ω → Bool) (s : Scale) (r : R → ℝ)
    (w : ℕ → Ω → ℝ) (c : ℕ → Check L) (t : ℕ) :
    (replay X s r w c t).Valid t := by
  induction t with
  | zero => exact initial
  | succ t ih => exact next _ ih _ _ _ _

theorem hit [Fintype L] [Fintype R] {t : ℕ} (h : P.Valid t)
    (s : Scale) (r : R → ℝ) (B : Launch L) (y : Readout L)
    (k : R) {i j : L} (hi : i ∈ B.active) (hj : j ∈ B.active)
    (hx : B.fails s (r k) y (i,j)) :
    i ∈ (P.after s r t (some B) y).support r k B.time t ∨
    j ∈ (P.after s r t (some B) y).support r k B.time t := by
  let q := (⟨i,j,B.time,t⟩ : MatchedPair L)
  have hh : q ∈ B.batch s (r k) t y :=
    mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,hx⟩,rfl⟩
  obtain ⟨p,hp,hb,x,hx,hy⟩ :=
    (Selection.possible (P k) _).choose_spec.2.2.2 (h k).1 q hh
  have hu := Nat.le_of_lt_succ (((P.next h s r (some B) y) k).2 p hp)
  have hmem : x ∈ (P.after s r t (some B) y).support r k B.time t :=
    (mem_support _ _ _ _ _ _).mpr ⟨k,le_rfl,p,hp,hb.symm,hu,hy⟩
  change x = i ∨ x = j at hx
  rcases hx with rfl|rfl
  · exact Or.inl hmem
  · exact Or.inr hmem

end Ledger
end
end SFM.EpochCounts
