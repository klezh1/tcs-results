module

public import SFM.SamplerTariffBudget

/-!
# A single sparse parcel

The first two schedules supply the fresh and the remeasured rows.
The third one patches the retained rows and has a separate deterministic
list. The installation ceilings and the incremental charge are checked
independently. This applies even on words outside the pilot support.
-/

@[expose] public section
namespace SFM.Prior.Control.Station
open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section
open BaseField FiniteMenu
variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Scale}
  {G : Grid s n} {C : Ground n → Type} {g : Ground n}
  {M : FiniteMenu.Global n} {π : Input n ι} {b t : ℕ}
  {E : Epoch g ι} {f : File s G ι C g} {u v : Desk T G ι C}
  {hu : u.positive} {hn : 2 ≤ n}
  {L : Inventory T G ι C}
  {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}
  (R : Station L M π hn t u hu b E f K)


theorem sparse_triple {a b : ℤ} {x y z : ℝ} (hab : a < b)
    (hx : x ≤ s.p a) (hy : y ≤ s.p a) (hz : z ≤ s.p a) :
    x+y+z ≤ s.p b := by
  linarith only [hx,hy,hz,s.nn a,s.step_le hab]

theorem sparse_three_fits {α β : Type} {a c d : List (Instruction α β)}
    (h : Large s n) (ha : Schedule.Fits a M) (hc : Schedule.Fits c M)
    (hd : Schedule.Fits d M)
    (hs : ((a ++ c ++ d).length:ℝ) ≤ s.p 31999825)
    (hcost : (Schedule.cost (a ++ c ++ d) n:ℝ) ≤ s.p 31999840) :
    Schedule.Fits (a ++ c ++ d) M := by
  have hs' : (a ++ c ++ d).length ≤ n := Nat.cast_le.mp
    (hs.trans ((s.mono (by decide : (31999825:ℤ) ≤ 32000000)).trans_eq (s.unit.trans h.actual)))
  have hp : Schedule.cost (a ++ c ++ d) n ≤ n := Nat.cast_le.mp
    (hcost.trans ((s.mono (by decide : (31999840:ℤ) ≤ 32000000)).trans_eq (s.unit.trans h.actual)))
  refine ⟨ha.input,ha.sized,ha.capacity,hs'.trans (Nat.le_self_pow (by decide) _),
    hp.trans M.ground_le,?_,?_⟩
  · intro I hi
    rcases List.mem_append.mp hi with hi|hi
    · exact (List.mem_append.mp hi).elim (ha.steps I) (hc.steps I)
    exact hd.steps I hi
  intro I hi
  rcases List.mem_append.mp hi with hi|hi
  · exact (List.mem_append.mp hi).elim (ha.heights I) (hc.heights I)
  exact hd.heights I hi

abbrev StripPool := List (Instruction (Fin E.live.size) R.center.projection.active.Index)

local notation "share" => (1/32 * budget π u hu b E f)

def sparseParcel (h : Large s n)
    (a c d : R.StripPool) (x y z : List (SetAt n))
    (ha : Schedule.Fits a M) (hc : Schedule.Fits c M) (hd : Schedule.Fits d M)
    (al : (a.length:ℝ) ≤ s.p 31999824) (cl : (c.length:ℝ) ≤ s.p 31999824)
    (dl : (d.length:ℝ) ≤ s.p 31999824)
    (ac : (Schedule.cost a n:ℝ) ≤ s.p 31999839)
    (cc : (Schedule.cost c n:ℝ) ≤ s.p 31999839)
    (dc : (Schedule.cost d n:ℝ) ≤ s.p 31999839)
    (hx : (x.length:ℝ) ≤ s.p 31999757) (hy : (y.length:ℝ) ≤ s.p 31999757)
    (hz : (z.length:ℝ) ≤ s.p 31999757)
    (pa : f.cache ≠ none → (x.length:ℝ) + (Schedule.cost a n:ℝ) ≤ share)
    (pc : f.cache ≠ none → (y.length:ℝ) + (Schedule.cost c n:ℝ) ≤ share)
    (pd : f.cache ≠ none → (Schedule.cost d n:ℝ) ≤ share)
    (pz : f.cache ≠ none → (z.length:ℝ) ≤ share) : R.Parcel := by
  have hs : ((a ++ c ++ d).length:ℝ) ≤ s.p 31999825 := by
    simp only [List.length_append,Nat.cast_add]
    exact sparse_triple (by decide) al cl dl
  have hp : (Schedule.cost (a ++ c ++ d) n:ℝ) ≤ s.p 31999840 := by
    simp only [Schedule.cost_append,Nat.cast_add]
    exact sparse_triple (by decide) ac cc dc
  refine ⟨a ++ c ++ d,x ++ y ++ z,sparse_three_fits h ha hc hd hs hp,hs,hp,?_,?_⟩
  · simp only [List.length_append,Nat.cast_add]
    exact sparse_triple (by decide) hx hy hz
  intro e
  simp only [List.length_append,Schedule.cost_append,Nat.cast_add]
  linarith only [pa e,pc e,pd e,pz e]

end
end SFM.Prior.Control.Station
