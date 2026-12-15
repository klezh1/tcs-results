module

public import SFM.InformationCostBranch
public import SFM.InformationCostTerminal

/-!
# The ordinary and retained laws in one epoch

At time t the sweep uses the exclusions through t. A new deletion made
by this sweep is recorded at the next boundary. Its update can use a
public no-op action, with no change to the ordinary posterior.
-/

@[expose] public section
namespace SFM.InformationCost
open Finset Prior Resample Movement Ticks Information RelativeGain FilterEpoch FilterSweep
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y ι B σ τ ε L : Type} {S : List Q → Type}
    [Fintype B] [Fintype ι] [Fintype R]
    {P : Kernels.Problem Ω Code Q A R Y S} {M : Macro ι Q R Y B σ τ S}
    {π : Kernels.Law Ω ι} {z : σ} {T : ℕ}
    {a x : Point ι R B T} {r r₀ : State ι Q σ}
    {u v : Stop (M.history P π z T)}

namespace Macro.Ready
variable (w : Ready P M π z T u a r)
include w

theorem ordinary (X : L → ι → Bool) (q : L × L) :
    born (startLaw u w.support) (bits Prod.fst X) q =
      born (r.rows w.positive) X q :=
  w.projects.probability (FilterEpoch.split X q)

variable (D : Source ι Q σ ε) (hs : D.stores P π.sample M z)
include hs

theorem weights (j : ℕ) (hj : j ≤ u.time a) :
    (D.now r).weight j = (M.node P π z T j a).weight := by
  let l := (List.ofFn a.2).take (u.time a)
  have hh : l.length = u.time a := by simp [l, w.time]
  have he := (D.inclusive P M π z hs l r w.state w.positive j (hj.trans hh.ge)).1
  unfold l at he
  rw [List.take_take,min_eq_left hj] at he
  exact he

theorem birth_weight (w₀ : Ready P M π z T v x r₀)
    (hx : 0 < kernel (M.history P π z T).μ v.view x a) (hj : v.time x ≤ u.time a) :
    (D.now r).weight (v.time x) = r₀.weight := by
  have hh : M.node P π z T (v.time x) a = M.node P π z T (v.time x) x :=
    congrArg (M.here P π z) (v.view_sound (positive_view v hx))
  rw [w.weights D hs _ hj,hh,w₀.state]
  rfl

theorem unremoved_iff (e : ε) :
    unremoved (D.log P M π z).erase e (u.time a) a ↔ ¬ (D.now r).lost e a.1 := by
  rw [unremoved, w.lost D hs]
  constructor
  · rintro h ⟨j,hj,hh⟩
    have hl : ∃ t, (D.log P M π z).hit e a t := ⟨j,hh⟩
    exact h _ ((Nat.find_min' hl hh).trans hj) (by rw [EpochLog.erase,dite_eq_left hl])
  · intro h j hj he
    exact h ⟨j,hj, (((D.log P M π z).first _ _ _).mp he).1⟩

theorem joint (e : ε) (X : L → ι → Bool) (i j : L) :
    gap (unremoved (D.log P M π z).erase e (u.time a))
      (bits Prod.fst X i) (bits Prod.fst X j)
      (kernel (M.history P π z T).μ u.view a) =
    gap (fun k => ¬ (D.now r).lost e k) (X i) (X j) (r.rows w.positive).p := by
  rw [Movement.gap_eq, Movement.gap_eq]
  refine w.event _ _ ?_
  intro y hy
  have he : u.time y = u.time a := congrArg Prod.fst (positive_view u hy)
  have hn := (w.same hy).unremoved_iff D hs e
  rw [he] at hn
  exact and_congr hn Iff.rfl

end Macro.Ready

namespace Source
variable (D : Source ι Q σ ε) (X : L → ι → Bool) (n : ℕ)
    (birth : Stop (M.history P π z T)) (ha : 0 < (M.history P π z T).μ.p a)
    (e : ε) (sweep : State ι Q σ → Prop)

def sweepAt (r : State ι Q σ) := D.owner r = e ∧ sweep r

/-- Current flags refer to a fixed epoch identifier, even on paths where
that epoch will end in the next step. -/
def timeline : Timeline (branch birth ha) (bits Prod.fst X) n :=
  visits birth ha (bits Prod.fst X) n (D.log P M π z).erase e
    (M.readAt P π z T False (D.sweepAt e sweep))
    (fun _ _ _ he => iff_of_eq (M.read_known P π z T False _ _ _ _ he))

theorem wake {t : ℕ} (ht : t < T) (hx : 0 < (startLaw birth ha).p x)
    (hw : (D.timeline X n birth ha e sweep).awake t x) :
    ∃ r, Macro.Ready P M π z T (launch (M.history P π z T) (⟨t,ht⟩ : Fin T)) x r ∧
      D.owner r = e ∧ sweep r := by
  have hh : M.readAt P π z T False (D.sweepAt e sweep) t x := hw.2
  let v := M.node P π z T t x
  change (match v.data with
    | .ready d => D.sweepAt e sweep (repack v d)
    | .busy _ => False) at hh
  cases hd : v.data with
  | ready d =>
    refine ⟨repack v d, ⟨(branch_support birth ha hx).1,ht.le,?_⟩, ?_⟩
    · change v = Macro.start (repack v d)
      unfold Macro.start repack
      dsimp only
      rw [← hd]
    · rwa [hd] at hh
  | busy _ =>
    rw [hd] at hh
    exact False.elim hh

end Source
end
end SFM.InformationCost
