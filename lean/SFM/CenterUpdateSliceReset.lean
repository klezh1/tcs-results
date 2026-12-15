module

public import SFM.CenterUpdateSliceStrip
public import SFM.EpochCountsTraces
public import SFM.LiveProgressStationary

/-!
# When the installed comparison ledger can be reused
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


theorem align_group (hd : D.sheets.depth j.1 = D'.sheets.depth j.1) :
    ∃ i : D.Groups j, i.1.val = i'.1.val ∧ i.2 = i'.2 := by
  have he := congrArg (fun v => Sparse.count (slope (Index m) (mesh s))
    (BaseField.span (Repair.Dyadic.unit (mesh s)) v) (E.D.radius j.1.1) j.2.1.val) hd
  exact ⟨(Fin.cast he.symm i'.1,i'.2),rfl,rfl⟩

namespace SameStrip

theorem quiet {Y : E.Watch R T' Z'} (J' : Projection Y g')
    (D' : Design Y.current k' n (mesh s)) (i' : D'.Groups j)
    (hv : i.1.val = i'.1.val) (hp : i.2 = i'.2)
    (hZ : Z = Z') (hpos : W.position = Y.position) (hg : g = g')
    (hbank : ∀ j z i, (D.bank j).raw z i = (D'.bank j).raw z i)
    (haux : D.aux = D'.aux)
    (hd : D.sheets.depth j.1 = D'.sheets.depth j.1)
    (hs : D.sheets.data j.1 = D'.sheets.data j.1) :
    SameStrip J J' D D' j i i' w := by
  let C := quiet_clean J J' hZ hpos hg low high
  exact ⟨hv,hp,⟨C,C.fixed_quiet D D' hbank haux,C.sheet_quiet D D' j.1 hd hs⟩⟩

theorem reset (hv : i.1.val = i'.1.val) (hp : i.2 = i'.2)
    (hZ : Z ⊆ Z') (hc : Common D D')
    (hk : s.p (-960000) < W.current.G.factor k)
    (hk' : s.p (-960000) < Y.current.G.factor k')
    (hd : D.sheets.depth j.1 = D'.sheets.depth j.1)
    (hs : W.current.G.factor j.1 ≤ s.p (-960000) →
      W.current.G.outside j.1 = Y.current.G.outside j.1)
    (ha : low ≤ 1)
    (hr : ¬ W.reprice Y H₀ i.2 w) :
    SameStrip J J' D D' j i i' w := by
  have ht : 0 < H₀ := (D.sparseBands J.active j i).positive
  have hh : 0 < high := by
    rw [stop_eq]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg _) ht.le) (by positivity)
  have hl : low ≤ high := by
    rw [Sparse.Parity.start,stop_eq]
    unfold Sparse.Parity.lo
    linarith only [ht]
  obtain ⟨hm,hr⟩ := not_or.mp hr
  obtain ⟨v,h,h'⟩ := hc (not_lt.mp hm)
  let C := clean J J' hZ ha hh hl (not_not.mp hr)
  have hu : ∀ x : Segment J low high, J.delegate x ∉ Y.moved := by
    intro x hx
    rcases not_not.mp hr (J.delegate x) hx with h₀ | h₁
    · exact h₀.1.not_ge x.property.1
    · exact x.property.2.not_ge h₁.1
  exact ⟨hv,hp,⟨C,C.fixed_reset D D' hZ hu h h' hk hk',
    C.sheet_reset D D' j.1 hd hs hZ hu⟩⟩

end SameStrip
end
end SFM.LiveProgress.Reset.Projection
