module
public import SFM.EpochCountsSchedule
public import SFM.EpochCountsReady

/-!
# The actual greedy support records satisfy both matching estimates

No proximal witness set, stopping calendar, matching or movement
hypothesis is required from the caller. These are all derived from
the same public schedule, the representative roster at birth and
the ordinary probability kernels.
-/

@[expose] public section
namespace SFM.EpochCounts.Schedule
open Finset Movement Resample Information Ticks Ticks.History Budget CenterUpdate
open scoped Classical
noncomputable section

variable {Ω T L E : Type*} [Fintype Ω] {H : History Ω T} {N n : ℕ}
  (U : Schedule H L E N) (s : Scale) (X : L → Ω → Bool)

theorem lower (ha : s.n = (n:ℝ)) :
    1 / (n:ℝ)^3 ≤ s.p (-32000032) := by
  rw [← ha]
  refine (InformationCost.birth_floor s).trans_eq ?_
  rw [← s.unit,s.mul,div_eq_iff (s.positive _).ne',s.mul]
  exact s.pzero.symm

theorem birth_d (e : E) (a : Ω) (i j : L) :
    (H.frame X ((U.born e).time a) a).d i j =
      gap (fun _ => True) (X i) (X j) (U.source e a) := by
  rw [source,(U.born e).row]
  rfl

theorem birth_b (e : E) (a : Ω) (i j : L) :
    (H.frame X ((U.born e).time a) a).b i j =
      means X (U.source e a) i - means X (U.source e a) j := by
  rw [source,(U.born e).row,H.frame_b]
  rfl

variable [Fintype E]

def calendar (r : ℝ) :=
  (U.offers s X r).calendar U.born U.finish U.intervals

theorem populated (e : E) {a : Ω} (ha : 0 < H.μ.p a) (r : ℝ) (i : L) :
    (U.calendar s X r).Density s X e a i
      (coefficient s X (U.source e a) (U.active e a) i) := by
  rcases Density.populated s (U.first X e ha) (U.active e a) i with h|⟨W,_,hc,hw⟩
  · exact Or.inl h
  · exact Or.inr ⟨W,hc,hw⟩

theorem violation {a : Ω} (ha : 0 < H.μ.p a) {r : ℝ} {p : MatchedPair L}
    (hp : p ∈ (U.offers s X r).final N a) :
    (U.calendar s X r).Violation s X a p r := by
  obtain ⟨e,he,hb,_,_,hf⟩ := U.selected s X hp
  let A := Density.birth s (U.first X e ha) (U.active e a)
  refine ⟨e,(U.offers s X r).sees U.born U.finish U.intervals hp hb he.1.le he.2.1,
    A.a p.left,A.a p.right,A.nn _,A.nn _,U.populated s X e ha r p.left,?_⟩
  rw [hb,U.birth_d X,U.birth_b X,H.frame_b]
  exact hf.2

def list (hn : s.n = (n:ℝ)) (r : ℝ) (hl : 0 < r) (hh : r ≤ 8) :
    ListAt s H X E N n r where
  calendar := U.calendar s X r
  pairs := (U.offers s X r).final N
  positive := hl
  bounded := hh
  matched a _ := by
    apply (U.offers s X r).matched U.born U.finish U.intervals
    intro p hp
    obtain ⟨e,he,hb,_⟩ := U.selected s X hp
    exact ⟨e,hb,he.1,he.2.1⟩
  floor a _ p hp := by
    obtain ⟨e,_,hb,_,_,hf⟩ := U.selected s X hp
    rw [hb,U.birth_d X]
    exact (lower s hn).trans hf.1
  violation _ ha _ hp := U.violation s X ha hp

variable {s}

def run (D : Grid s n) (hn : s.n = (n:ℝ)) : Levels s H X E N n D.radius :=
  fun k => U.list s X hn (D.radius k) (D.positive _) (D.high k)

variable (D : Grid s n) (hn : s.n = (n:ℝ)) [Fintype L]

/-- At any active check, a failed test has an endpoint already in
this radius's growing support, including this visit's new insertions. -/
theorem covered {e : E} {t : ℕ} {a : Ω} (h : U.available t a e)
    (k : D.Radius) {i j : L} (hi : i ∈ U.active e a) (hj : j ∈ U.active e a)
    (hf : U.fails s X (D.radius k) t a e (i,j)) :
    i ∈ Levels.growing (U.run X D hn) k a ((U.born e).time a) t ∨
    j ∈ Levels.growing (U.run X D hn) k a ((U.born e).time a) t := by
  have ht := h.2.1.trans (U.intervals.last e a)
  have hp := (U.in_batch s X (r := D.radius k) (t := t) (a := a)
    (p := U.edgeAt t a e (i,j))).mpr ⟨e,h,(i,j),hi,hj,hf,rfl⟩
  obtain ⟨q,hq,hq',hb,x,hx,hy⟩ := (U.offers s X (D.radius k)).hit ht hp
  have hh : x ∈ Levels.growing (U.run X D hn) k a ((U.born e).time a) t :=
    (Levels.growing_mem _).mpr ⟨k,le_rfl,q,hq,hb.symm,hq',hy⟩
  change x = i ∨ x = j at hx
  rcases hx with rfl | rfl
  · exact Or.inl hh
  · exact Or.inr hh

theorem active_member (e : E) (a : Ω) {k : D.Radius} {t : ℕ} {i : L}
    (he : (U.born e).time a < (U.finish e).time a)
    (hi : i ∈ Levels.growing (U.run X D hn) k a ((U.born e).time a) t) :
    i ∈ U.active e a := by
  obtain ⟨l,_,p,hp,hb,_,h⟩ := (Levels.growing_mem _).mp hi
  obtain ⟨f,hf,hbf,hl,hr,_⟩ := U.selected s X (r := D.radius l) hp
  have hb' := hb.symm.trans hbf
  have heq := U.intervals.disjoint ((U.born e).time a) a e f ⟨le_rfl,he⟩
    ⟨hb'.ge,hb'.trans_lt (hf.1.trans_le hf.2.1)⟩
  rw [heq]
  rcases h with rfl|rfl
  · exact hl
  · exact hr

end
end SFM.EpochCounts.Schedule
