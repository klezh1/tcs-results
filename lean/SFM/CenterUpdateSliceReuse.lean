module

public import SFM.CenterUpdateSliceReset
public import SFM.EpochCountsCharged

/-!
# Each uncharged sparse row has an earlier equivalent ledger
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Projection
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch
open scoped Classical
noncomputable section

variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Budget.Scale} {n m : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T R' T' : E.Row} {Z Z' : Finset (Index m)}
    {W : E.Watch R T Z} {Y : E.Watch R' T' Z'} {g g' : Ground m}
    (J : Projection W g) (J' : Projection Y g') {a b : ℝ}

variable {R'' T'' : E.Row} {Z'' : Finset (Index m)} {V : E.Watch R'' T'' Z''}
    {g'' : Ground m} (J'' : Projection V g'')
    {k k' k'' : E.SlotIndex}
    (D : Design W.current k n (mesh s)) (D' : Design Y.current k' n (mesh s)) (D'' : Design V.current k'' n (mesh s))
    (j : Design.Entries (Index m) E.SlotIndex n)
    (i : D.Groups j) (i' : D'.Groups j) (i'' : D''.Groups j)
    (w : Sparse.Parity.Rows (n^2))

open Sparse.Parity
local notation "H₀" => Design.height D j i
local notation "H₁" => Design.height D' j i'
local notation "x₀" => number (Prod.snd i) w
local notation "x₁" => number (Prod.snd i') w
local notation "low" => BaseField.Windows.lo H₀ x₀ - H₀/4
local notation "high" => BaseField.Windows.hi H₀ x₀ + H₀/4


theorem reuse_reset (hZ : Z ⊆ Z') (hc : Common D D')
    (hk : s.p (-960000) < W.current.G.factor k)
    (hk' : s.p (-960000) < Y.current.G.factor k')
    (hd : D.sheets.depth j.1 = D'.sheets.depth j.1)
    (hs : W.current.G.factor j.1 ≤ s.p (-960000) →
      W.current.G.outside j.1 = Y.current.G.outside j.1)
    (hr : ¬W.charged Y H₁ i'.2 w) :
    ∃ i : D.Groups j, SameStrip J J' D D' j i i' w := by
  obtain ⟨a,hv,hp⟩ := align_group D D' j i' hd
  have ht : D.height j a = H₁ := congrArg₂
    (fun e v => Sparse.period (Repair.Dyadic.unit (mesh s)) (e + j.2.1.val) v) hd hv
  rw [← ht,← hp] at hr
  obtain ⟨hr,ha⟩ := not_or.mp hr
  exact ⟨a,SameStrip.reset J J' D D' j a i' w hv hp hZ hc hk hk' hd hs (not_lt.mp ha) hr⟩

theorem reuse_strip_quiet {Y : E.Watch R T' Z'} (J' : Projection Y g')
    (A : E.Palette) (hz : (Z.card : ℝ) ≤ s.p 2240000)
    (hz' : (Z'.card : ℝ) ≤ s.p 2240000)
    (hr : ∀ u ∉ Z, R.visit.rep E.order u = u)
    (hr' : ∀ u ∉ Z', R.visit.rep E.order u = u)
    (i' : (Y.installed A hz' hr').Groups j) (hZ : Z = Z')
    (hpos : W.position = Y.position) (hg : g = g')
    (he : W.current.G.outside j.1 = Y.current.G.outside j.1) :
    ∃ i : (W.installed A hz hr).Groups j,
      SameStrip J J' (W.installed A hz hr) (Y.installed A hz' hr') j i i' w := by
  subst Z'
  have hd := congrFun (W.depth_eq A hz hr Y hz' hr') j.1
  obtain ⟨a,hv,hp⟩ := align_group (W.installed A hz hr) (Y.installed A hz' hr') j i' hd
  let C := quiet_clean J J' rfl hpos hg
    (BaseField.Windows.lo ((W.installed A hz hr).height j a) (number a.2 w) -
      ((W.installed A hz hr).height j a)/4)
    (BaseField.Windows.hi ((W.installed A hz hr).height j a) (number a.2 w) +
      ((W.installed A hz hr).height j a)/4)
  exact ⟨a,hv,hp,⟨C,C.fixed_quiet _ _ (W.bank_eq A hz hr Y hz' hr' rfl)
    (W.same_auxiliary Y rfl),C.sheet_quiet _ _ j.1 hd
      (constant_data J J' A hz hr j.1 hpos he)⟩⟩

end
end SFM.LiveProgress.Reset.Projection
