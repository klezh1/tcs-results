module

public import SFM.EpochCountsZero

/-!
# Concrete marks and coverage of zero classes

The signed and rejected tests have separate monotone matchings. The
ordinary freshness check forces the rejection threshold whenever a
formerly separated pair first has retained distance zero. This covers
the entire class even if old selected edges are never reconsidered.
-/

@[expose] public section
namespace SFM.EpochCounts.Marking.Program
open Finset Movement Resample Information Ticks Ticks.History Budget
open scoped Classical
noncomputable section

variable {Ω T L E : Type*} [Fintype Ω] {H : History Ω T} {N n : ℕ}
   {U : Schedule H L E N} (P : Program U) (s : Scale) (X : L → Ω → Bool) (z : Bool → L)

/-- The local checks needed for accounting zero merges, including
merges against fixed bits. -/
def Regular :=
  ∀ a, 0 < H.μ.p a → ∀ e t, P.awake e t a → ∀ pin i j,
    (Test.missing pin).allowed (U.active e a) i j →
    let k := target z pin j
    let d := (Readout.raw X (U.source e a)).d i k
    s.p (-32000032) ≤ d ∧ 9/10 * d ≤ (P.row X e t a).now.d i k

theorem fails_zero (hr : P.Regular s X z) {a : Ω} (ha : 0 < H.μ.p a) {e : E} {t : ℕ}
    (hp : P.awake e t a) {pin : Option Bool} {i j : L}
    (hi : (Test.missing pin).allowed (U.active e a) i j)
    (hz : (P.row X e t a).joint i (target z pin j) = 0) :
    (Test.missing pin).fails s z (Readout.raw X (U.source e a)) (P.row X e t a) i j := by
  obtain ⟨hd,hm⟩ := hr a ha e t hp pin i j hi
  refine ⟨hd,?_⟩
  rw [hz,sub_zero]
  exact (mul_lt_mul_of_pos_right
    ((s.small (show (-960000:ℤ) < 0 by decide)).trans_lt (by norm_num : (1:ℝ)/32 < 9/10))
    ((s.positive _).trans_le hd)).trans_le hm

variable [Fintype L] [Fintype E] {s}
   (D : Grid s n) (hs : s.n = (n:ℝ)) (hc : P.Calibrated s X z n)

def marks : Marks (U.run X D hs) (fun e a => P.erase e a ≠ none) (Bands n) (Ticket N L) T where
  fresh := P.motion s X z
  matching a _ := P.matching s X z a
  moved a _ := P.moved s X z hs a
  band e j := P.band s X z hc e j.1 j.2
  first e _ i a := ((U.born e).time a,i.2.1)
  second e _ i a := ((U.born e).time a,i.2.2)
  zeros := P.zeros X

theorem rejected (hn : 2 ≤ n) {a : Ω} (ha : 0 < H.μ.p a) {e : E} {pin : Option Bool}
    {p : MatchedPair L} (hp : p ∈ P.selected s X z e (.missing pin) a)
    {x : L} (hx : p.endpoint x) :
    ((U.born e).time a,x) ∈ (P.marks X z D hs hc).rejected a := by
  obtain ⟨l,i,hi,rfl⟩ := P.accounted s X z e pin hn hs ha hp
  refine mem_biUnion.mpr ⟨e,mem_univ _,mem_biUnion.mpr ⟨(pin,l),mem_univ _,
    mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,?_⟩⟩⟩
  rcases hx with rfl|rfl
  · exact mem_insert_self _ _
  · exact mem_insert_of_mem (mem_singleton_self _)

theorem fixed (hn : 2 ≤ n) (hr : P.Regular s X z)
    {a : Ω} (ha : 0 < H.μ.p a) {e : E} {t : ℕ} (hp : P.awake e t a)
    {i : L} (hi : i ∈ U.active e a) (b : Bool) (hz : (P.row X e t a).joint i (z b) = 0) :
    ((U.born e).time a,i) ∈ (P.marks X z D hs hc).rejected a := by
  have hh : (Test.missing (some b)).allowed (U.active e a) i i := ⟨hi,rfl⟩
  obtain ⟨p,h,_,hx⟩ := P.covers s X z hp hh (P.fails_zero s X z hr ha hp hh hz)
  exact P.rejected X z D hs hc hn ha h (or_self_iff.mp hx)

theorem covered (hn : 2 ≤ n) (hr : P.Regular s X z) :
    (P.marks X z D hs hc).Covered := by
  intro a ha
  refine ⟨P.classAt X a,?_,?_⟩
  · intro x hx
    obtain ⟨y,hne,he⟩ := (mem_filter.mp hx).2
    exact ⟨y,hne,(P.class_iff X).mpr he⟩
  intro x y hne he
  obtain ⟨e,t,hp,_,hx,hy,hi,hj,hh⟩ := ((P.class_iff X).mp he).resolve_left hne
  have hd : x.2 ≠ y.2 := fun h => hne (Prod.ext (hx.trans hy.symm) h)
  have hu : (Test.missing none).allowed (U.active e a) x.2 y.2 := ⟨hi,hj,hd⟩
  have hz := (P.same_iff X ha x.2 y.2).mp hh
  obtain ⟨p,h,_,hs'⟩ := P.covers s X z hp hu (P.fails_zero s X z hr ha hp hu hz)
  rcases hs' with hs'|hs'
  · have hm := P.rejected X z D hs hc hn ha h hs'
    rw [← hx,Prod.mk.eta] at hm
    exact Or.inl hm
  · have hm := P.rejected X z D hs hc hn ha h hs'
    rw [← hy,Prod.mk.eta] at hm
    exact Or.inr hm

theorem pending (hn : 2 ≤ n) {a : Ω} (ha : 0 < H.μ.p a) {e : E} {m : Test}
    {p : MatchedPair L} (hp : p ∈ P.selected s X z e m a) {i : L} (hi : p.endpoint i) :
    ((U.born e).time a,i) ∈ (P.marks X z D hs hc).labels a := by
  cases m with
  | drift =>
    apply mem_union_left
    apply mem_union_right
    have hh : p ∈ (P.marks X z D hs hc).fresh a := mem_biUnion.mpr ⟨e,mem_univ _,hp⟩
    rw [← (P.receipt s X z hp).2.1]
    rcases hi with rfl | rfl
    · exact mem_union_left _ (mem_image.mpr ⟨p,hh,rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨p,hh,rfl⟩)
  | missing b => exact mem_union_right _ (mem_union_left _ (P.rejected X z D hs hc hn ha hp hi))

end
end SFM.EpochCounts.Marking.Program
