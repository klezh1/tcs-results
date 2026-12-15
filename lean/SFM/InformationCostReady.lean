module

public import SFM.InformationCostArchive

/-!
# Local laws at arbitrary public stopping times

On a supported boundary the prior rows are an exact projection of the
stopped law. In particular every proposed deterministic observation of
the row has the same information charge on the stored words as on the
global frozen records.
-/

@[expose] public section
namespace SFM.InformationCost.Macro
open Finset Prior Budget Movement Information RelativeGain Resample
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y ι B σ τ ε L : Type} {S : List Q → Type}
    [Fintype B] [Fintype ι] [Fintype R]
    {P : Kernels.Problem Ω Code Q A R Y S} {M : Macro ι Q R Y B σ τ S}
    {π : Kernels.Law Ω ι} {z : σ} {T : ℕ}

structure Ready (P : Kernels.Problem Ω Code Q A R Y S) (M : Macro ι Q R Y B σ τ S)
    (π : Kernels.Law Ω ι) (z : σ) (T : ℕ) (u : Stop (M.history P π z T))
    (a : Point ι R B T) (r : State ι Q σ) : Prop where
  support : 0 < (M.history P π z T).μ.p a
  time : u.time a ≤ T
  state : M.node P π z T (u.time a) a = start r

namespace Ready
variable {u : Stop (M.history P π z T)} {a : Point ι R B T} {r : State ι Q σ}
    (v : Ready P M π z T u a r)

include v

theorem positive : r.positive := by
  have h : (M.node P π z T (u.time a) a).positive :=
    (M.rule P π.sample).read_positive P π (.ready z) a v.time v.support
  rw [v.state] at h
  exact h

theorem same {w : Point ι R B T} (hw : 0 < kernel (M.history P π z T).μ u.view a w) :
    Ready P M π z T u w r := by
  have ht := positive_view u hw
  have he : u.time w = u.time a := congrArg Prod.fst ht
  have hh : M.node P π z T (u.time a) w = M.node P π z T (u.time a) a :=
    congrArg (M.here P π z) (u.view_sound ht)
  refine ⟨?_,he.le.trans v.time,by rw [he, hh, v.state]⟩
  exact lt_of_le_of_ne ((M.history P π z T).μ.nonneg _) fun h => hw.ne' (by
    simp only [kernel, ← h, zero_div, ite_self])

theorem projects : Projects (r.rows v.positive) (startLaw u v.support) Prod.fst := by
  intro f
  have hh := (M.rule P π.sample).read_posterior P π (.ready z) a v.time v.support f
  have he := v.state
  unfold node here at he
  dsimp only at hh
  change ∑ w, kernel (M.history P π z T).μ u.view a w * f w.1 = _
  rw [u.row]
  refine hh.trans ?_
  simp only [avg, State.rows, State.mass, he]
  rfl

theorem row_pos {w : Point ι R B T} (hw : 0 < kernel (M.history P π z T).μ u.view a w) :
    0 < (r.rows v.positive).p w.1 :=
  v.projects.positive hw

theorem event (A : Point ι R B T → Prop) (G : ι → Prop)
    (he : ∀ w, 0 < kernel (M.history P π z T).μ u.view a w → (A w ↔ G w.1)) :
    prob (kernel (M.history P π z T).μ u.view a) A = prob (r.rows v.positive).p G := by
  rw [← v.projects.probability G]
  unfold prob
  apply sum_congr rfl
  intro w _
  rcases (kernel_nonneg (M.history P π z T).μ u.view a w).eq_or_lt with hw | hw
  · simp [startLaw, ← hw]
  · simp only [startLaw, flag, he w hw]

variable (D : Source ι Q σ ε) (hs : D.stores P π.sample M z)
include hs

theorem now_time : (D.now r).time = u.time a := by
  have he := D.replay P M π z hs ((List.ofFn a.2).take (u.time a)) r v.state v.positive
  exact he.1.trans (by simp [v.time])

theorem fresh (j : ℕ) (hj : j ≤ u.time a) :
    (∃ e, (D.log P M π z).erase e a = some j) ↔ (D.now r).fresh j a.1 := by
  let l := (List.ofFn a.2).take (u.time a)
  have hh : l.length = u.time a := by simp [l, v.time]
  have he := D.agree_fresh P M π z hs l r v.state v.positive j (hj.trans hh.ge)
  rw [show l.take j = (List.ofFn a.2).take j by
    rw [show l = _ from rfl,List.take_take,min_eq_left hj]] at he
  rw [he]
  exact (D.log P M π z).removal a j (hj.trans v.time)

theorem owner (j : ℕ) (hj : j ≤ u.time a) :
    (D.now r).owner j = (D.log P M π z).epoch a j := by
  let l := (List.ofFn a.2).take (u.time a)
  have hh : l.length = u.time a := by simp [l, v.time]
  have he := (D.inclusive P M π z hs l r v.state v.positive j (hj.trans hh.ge)).2.1
  unfold l at he
  rw [List.take_take,min_eq_left hj] at he
  exact he

theorem marked (j : ℕ) (hj : j ≤ u.time a) :
    (D.now r).reject j a.1 ↔ (D.log P M π z).rejects a j := by
  let l := (List.ofFn a.2).take (u.time a)
  have hh : l.length = u.time a := by simp [l, v.time]
  have he := (D.inclusive P M π z hs l r v.state v.positive j (hj.trans hh.ge)).2.2
  unfold l at he
  rw [List.take_take,min_eq_left hj] at he
  rw [he]
  exact Iff.rfl

theorem gain [Fintype L] {W : Type*} (X : L → ι → Bool) (s : Scale) (n : ℕ)
    (b : ℝ) (f : ι → W) :
    decrease (startLaw u v.support) (fun w => f w.1) (bits Prod.fst X)
      (records (bits Prod.fst X) s n T (D.log P M π z).erase u) b s.n =
    decrease (r.rows v.positive) f X (D.words X s n T r) b s.n := by
  let Z := D.log P M π z
  let R₀ := records (bits Prod.fst X) s n T Z.erase u
  let R₁ := D.words X s n T r
  have he (j : Levels n) (w : Point ι R B T) (hw : 0 < (startLaw u v.support).p w) :
      R₀.record j w = R₁.record j w.1 := by
    have ha := D.agree P M π z hs X s n T ((List.ofFn a.2).take (u.time a)) r
      v.state v.positive
    unfold R₁
    rw [ha]
    exact frozen_rule P (M.rule P π.sample) π (.ready z) X Z.fresh s n T Z.erase
      (Z.row_removal P (M.rule P π.sample) π (.ready z) T) u a v.time j w hw
  exact (decrease_agree (D := R₀) (E := pull Prod.fst R₁) (bits Prod.fst X)
    b s.n (startLaw u v.support) (fun w => f w.1) rfl he).trans
      (v.projects.decrease_eq X R₁ b s.n f (fun w => f w.1) (fun _ _ _ _ => Iff.rfl))

end Ready
end
end SFM.InformationCost.Macro
