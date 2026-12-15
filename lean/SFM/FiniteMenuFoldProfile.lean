module

public import SFM.FiniteMenuBirthRefresh
public import SFM.FiniteMenuConstantCuts
public import SFM.LiveProgressPersistence
public import SFM.BaseFieldCard

/-!
# Installing and maintaining every primary fold

A raw field at a span above the diameter cutoff is constant. Its physical
masks are covered by the ordinary cuts. At every other span we can use
the mesh interval charge, or buy the whole list afresh for a small ground.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Projection
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch BaseField Repair.Dyadic
open scoped Classical
noncomputable section

variable {L Ω γ : Type} [Fintype L] [Fintype Ω] [Fintype γ] [DecidableEq γ]
    {s : Budget.Scale} {n m : ℕ} {E : Host.Epoch s n (Index m) L Ω}
    {R T R' T' : E.Row} {Z Z' : Finset (Index m)}
    {W : E.Watch R T Z} {Y : E.Watch R' T' Z'} {g g' : Ground m}
    (J : Projection W g) (J' : Projection Y g')
    {k k' : E.SlotIndex} (D : Design W.current k n (mesh s))
    (D' : Design Y.current k' n (mesh s))
    (ρ : Labels γ (Fin m))

abbrev FoldIndex (m : ℕ) (s : Budget.Scale) :=
  Windows.Direction (Fintype.card (Index m)) (mesh s)

def foldTicks (dir : FoldIndex m s) : ℕ := 2^(dir.1.val-dir.2.2.val)

def fold (dir : FoldIndex m s) :=
  Windows.pull D.bank (plateau (mesh s)) (lift J.active) dir

def profile (dir : FoldIndex m s) :=
  Repair.primary J.active.layout.q (fold J D dir)
    (RelativeGain.Masks.project (compose ρ g.labels) J.active.layout.A)

def HighFlat : Prop :=
  ∀ j, 4*s.p (-15872000) < span (unit (mesh s)) j.val → ∀ z i, (D.bank j).raw z i = 0

variable (dir : FoldIndex m s)

theorem narrow (i : J.active.Index) :
    |fold J D dir i| ≤ (foldTicks dir:ℝ) * (unit (mesh s)/2) := by
  refine (Windows.pull_bound D.bank (lift J.active) (plateau_pos _).le
    (plateau_lt _) (unit_pos _) dir i).trans_eq ?_
  rw [Windows.height,BaseField.span,foldTicks]
  push_cast
  ring

theorem aligned_fold (i : J.active.Index) :
    Repair.aligned 0 (unit (mesh s)/2) (fold J D dir i) := by
  obtain ⟨h,h'⟩ := (D.bank dir.1).raw_range
    (span_pos (unit_pos _) _).le dir.2.1 (lift J.active i)
  exact offset_lattice (plateau_pos _).le (plateau_lt _) (unit_pos _) h h'
    (Nat.le_of_lt_succ dir.2.2.isLt)

theorem tick_span : (foldTicks dir:ℝ)*unit (mesh s) ≤ span (unit (mesh s)) dir.1.val := by
  rw [foldTicks,BaseField.span]
  push_cast
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)) (unit_pos _).le

theorem initial :
    s.p 64 * ((profile J D ρ dir).card:ℝ) ≤
      8*(2*s.p 64*((univ.image W.current.q).card:ℝ) +
        2*bins (Fintype.card (Index m))*(Fintype.card (Index m):ℝ)) + s.p 64 := by
  have hc : (profile J D ρ dir).card ≤
      8*(Repair.scorePairs (W.current.q ∘ lift J.active) (fold J D dir)).card + 1 :=
    Repair.primary_card _ _ _
  have hp := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hc) (s.nn 64)
  push_cast at hp
  have hb := Windows.pull_card_all D.bank (plateau (mesh s)) (lift J.active)
    W.current.q (unit_pos _) (s.positive 64) dir
  unfold fold at hp
  linarith only [hp,hb]

theorem flat {K : Type} (x : Repair.Layout (Fin m) K) (hx : x.pos = W.position)
    (hd : HighFlat D) (ht : 4*s.p (-15872000) < span (unit (mesh s)) dir.1.val) :
    profile J D ρ dir ⊆
      Repair.cuts (expand ρ ∅) (Projection.blocks ρ) (size (mesh s)) x := by
  apply J.flat_cuts ρ x hx (fold J D dir) (c := offset (plateau (mesh s))
    (unit (mesh s)) dir.1.val 0 dir.2.2.val)
  intro i
  simp only [fold,Windows.pull,angle,Function.comp_apply,hd dir.1 ht]

variable {l : List (Finset γ)}

theorem restore {v : Reference m (mesh s)} (h : Uses D v) (h' : Uses D' v)
    (hZ : Z ⊆ Z') (hp : profile J D ρ dir ⊆ l.toFinset) :
    (Repair.fresh l (profile J' D' ρ dir)).length ≤
      4*(Z'.card*(2*Repair.jumpCap s+2*foldTicks dir+1)) + 1 := by
  exact J.track_refresh J' ρ _ _ (narrow J D dir) (aligned_fold J D dir)
    (narrow J' D' dir) (aligned_fold J' D' dir) (pow_pos (by decide) _) hZ
    (fun _ ha _ _ hi hi' => pull J J' D D' hZ ha hi hi' h h' dir) hp

theorem tiny : (Repair.fresh l (profile J D ρ dir)).length ≤ 8*m+1 :=
  J.track_short ρ (fold J D dir) l

end
end SFM.LiveProgress.Reset.Projection
