module

public import SFM.InformationCostReady
public import SFM.FilterWatchClock

/-!
# Reading the retained rows at a public visit

The retained set is evaluated for every hypothetical row. A public
birth time suffices to read it from the stored fresh exclusions. Busy
ticks can have an unrelated epoch tag because they never reject.
-/

@[expose] public section
namespace SFM.InformationCost
open Finset Prior Budget Movement Information RelativeGain Resample
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y ι B σ τ ε L : Type} {S : List Q → Type}

namespace Memory
variable (d : Memory ι ε)

def retained (birth : ℕ) (i : ι) : Prop :=
  ∀ j, birth ≤ j → j ≤ d.time → ¬ d.fresh j i

def lost (e : ε) (i : ι) : Prop :=
  ∃ j, j ≤ d.time ∧ d.owner j = e ∧ d.reject j i

/-- Only tags at actual rejections matter. -/
def segment (e : ε) (birth : ℕ) : Prop :=
  ∀ j, j ≤ d.time → ∀ i, d.reject j i → (d.owner j = e ↔ birth ≤ j)

theorem retained_iff (e : ε) (birth : ℕ) (h : d.segment e birth) (i : ι) :
    d.retained birth i ↔ ¬ d.lost e i := by
  constructor
  · intro hk hl
    obtain ⟨ht,he,hr⟩ := Nat.find_spec hl
    refine hk _ ((h _ ht i hr).mp he) ht ⟨hr, ?_⟩
    intro j hj ho hd
    exact Nat.find_min hl hj ⟨hj.le.trans ht, ho.trans he, hd⟩
  · intro hk j hj ht hr
    exact hk ⟨j,ht,(h _ ht i hr.1).mpr hj,hr.1⟩

theorem lost_put (w : ι → ℝ) (f : ε) (u : ι → Prop) (e : ε) (i : ι) :
    (d.put w f u).lost e i ↔ (∃ j, j < d.time ∧ d.owner j = e ∧ d.reject j i) ∨
      f = e ∧ u i := by
  constructor
  · rintro ⟨j,hj,he,hr⟩
    change j ≤ d.time at hj
    rcases hj.eq_or_lt with h | h
    · exact .inr (by simpa [put,h] using And.intro he hr)
    · exact .inl ⟨j,h,by simpa [put,h] using And.intro he hr⟩
  · rintro (⟨j,hj,he,hr⟩ | ⟨he,hr⟩)
    · exact ⟨j,hj.le,by simpa [put,hj] using And.intro he hr⟩
    · exact ⟨d.time,le_rfl,by simpa [put] using And.intro he hr⟩

end Memory

namespace Macro.Ready
variable [Fintype B] [Fintype ι] [Fintype R]
    {P : Kernels.Problem Ω Code Q A R Y S} {M : Macro ι Q R Y B σ τ S}
    {π : Kernels.Law Ω ι} {z : σ} {T : ℕ}
    {u : Stop (M.history P π z T)} {a : Point ι R B T} {r : State ι Q σ}
    (v : Ready P M π z T u a r)
    (D : Source ι Q σ ε) (hs : D.stores P π.sample M z)

include v hs

theorem alive (birth : Point ι R B T → ℕ) :
    FilterTrigger.alive (D.log P M π z).erase birth u a ↔
      (D.now r).retained (birth a) a.1 := by
  rw [FilterTrigger.alive, Memory.retained, v.now_time D hs]
  exact forall_congr' fun j => forall_congr' fun _ => forall_congr' fun hj =>
    not_congr (v.fresh D hs j hj)

theorem lost (e : ε) : (D.now r).lost e a.1 ↔
    ∃ j, j ≤ u.time a ∧ (D.log P M π z).hit e a j := by
  rw [Memory.lost, v.now_time D hs]
  refine exists_congr fun j => and_congr_right fun hj => ?_
  rw [v.owner D hs j hj, v.marked D hs j hj, EpochLog.hit]
  exact (and_iff_right (hj.trans v.time)).symm

theorem loss_final (e : ε) (ht : u.time a = T) :
    (D.log P M π z).erase e a ≠ none ↔ (D.now r).lost e a.1 := by
  rw [EpochLog.occurs, v.lost D hs, ht]
  exact exists_congr fun _ => ⟨fun h => ⟨h.1,h⟩, And.right⟩

theorem erasure (e : ε) (h : (D.now r).lost e a.1) :
    (D.log P M π z).erase e a ≠ none := by
  obtain ⟨j,_,hh⟩ := (v.lost D hs e).mp h
  exact ((D.log P M π z).occurs e a).mpr ⟨j,hh⟩

theorem retention (birth : Point ι R B T → ℕ)
    (hb : ∀ w, u.view w = u.view a → birth w = birth a)
    {w : Point ι R B T} (hw : 0 < kernel (M.history P π z T).μ u.view a w) :
    FilterTrigger.alive (D.log P M π z).erase birth u w ↔
      (D.now r).retained (birth a) w.1 := by
  rw [(v.same hw).alive D hs birth, hb w (positive_view u hw)]

theorem kept (birth : Point ι R B T → ℕ)
    (hb : ∀ w, u.view w = u.view a → birth w = birth a) :
    prob (kernel (M.history P π z T).μ u.view a)
      (FilterTrigger.alive (D.log P M π z).erase birth u) =
    prob (r.rows v.positive).p ((D.now r).retained (birth a)) :=
  v.event _ _ (fun _ hw => v.retention D hs birth hb hw)

theorem gap_eq (birth : Point ι R B T → ℕ)
    (hb : ∀ w, u.view w = u.view a → birth w = birth a) (f g : ι → Bool) :
    gap (FilterTrigger.alive (D.log P M π z).erase birth u)
      (fun w => f w.1) (fun w => g w.1) (kernel (M.history P π z T).μ u.view a) =
    gap ((D.now r).retained (birth a)) f g (r.rows v.positive).p := by
  rw [Movement.gap_eq, Movement.gap_eq]
  exact v.event _ _ fun _ hw => and_congr (v.retention D hs birth hb hw) Iff.rfl

end Macro.Ready
end
end SFM.InformationCost
