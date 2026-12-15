module

public import SFM.FiniteMenuRowRead
public import SFM.FiniteMenuSlotNames
public import SFM.LiveProgressQuietAngle
public import SFM.CenterUpdateQuiet

/-!
# Exact equality of the sparse measurements on an unchanged watch
-/

@[expose] public section
noncomputable section
namespace SFM.Sparse.Parity.Plan
open Finset RestrictionAudit Local
open scoped Classical

variable {β ι κ γ : Type} [Fintype β] [DecidableEq β] [Fintype γ]
  [DecidableEq γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {f : Labels β ι} {g : Labels β κ} {q : ι → ℝ} {r : κ → ℝ}
  {φ : ℕ → ι → ℝ} {ψ : ℕ → κ → ℝ} {K K' m k : ℕ}
  {R R' : ℕ → ℝ} {h h' : ℕ → ℕ} {ζ δ : ℝ} {D : Finset ι} {D' : Finset κ}
  (P : Plan q φ K m h R ζ D δ k) (Q : Plan r ψ K' m h' R' ζ D' δ k)
  (ρ : Labels γ β)

theorem quiet (hf : full f) (hg : full g) (hK : K = K') (hh : h = h') (hR : R = R')
    (he : ∀ u < K, record f q (φ u) = record g r (ψ u)) :
    P.sheet (expand ρ ∘ expand f) = Q.sheet (expand ρ ∘ expand g) := by
  subst K' h' R'
  refine congrArg (fun z => (univ : Finset (Families K)).biUnion z) ?_
  funext i
  refine congrArg (fun z => (univ : Finset (Rows m)).biUnion z) ?_
  funext u
  exact P.row_eq Q ρ i u hf hg (fun a => Or.inl (congrFun (he _ i.1.isLt) a))

end SFM.Sparse.Parity.Plan

namespace SFM.LiveProgress.Reset.Projection
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch Sparse
open scoped Classical

variable {L Ω γ : Type} [Fintype L] [Fintype Ω] [Fintype γ] [DecidableEq γ]
    {s : Budget.Scale} {n m : ℕ} {E : Host.Epoch s n (Index m) L Ω}
    {R T T' : E.Row} {Z Z' : Finset (Index m)}
    {W : E.Watch R T Z} {Y : E.Watch R T' Z'} {g g' : Ground m}
    (J : Projection W g) (J' : Projection Y g')
    (ρ : Labels γ (Fin m))
    (A : E.Palette) (hz : (Z.card : ℝ) ≤ s.p 2240000)
    (hz' : (Z'.card : ℝ) ≤ s.p 2240000)
    (hr : ∀ i ∉ Z, R.visit.rep E.order i = i)
    (hr' : ∀ i ∉ Z', R.visit.rep E.order i = i)

theorem quiet_shelf (w : E.SlotIndex) (hp : W.position = Y.position) (hZ : Z = Z')
    (he : W.current.G.outside w = Y.current.G.outside w) :
    shelf J (W.installed A hz hr) ρ w = shelf J' (Y.installed A hz' hr') ρ w := by
  subst Z'
  have hd := congrFun (W.depth_eq A hz hr Y hz hr) w
  unfold shelf
  rw [project_eq,project_eq]
  refine congrArg (fun z => (univ : Finset (FieldIndex n (Fintype.card (Index m)))).biUnion z) ?_
  funext t
  apply Sparse.Parity.Plan.quiet _ _ _ (all_names J) (all_names J')
  · exact congrArg (fun b => count (slope (Index m) (mesh s))
      (BaseField.span (Repair.Dyadic.unit (mesh s)) b) (W.current.G.factor w) t.1) hd
  · exact congrArg (fun b => quarter (b+t.1)) hd
  · exact congrArg (fun b => period (Repair.Dyadic.unit (mesh s)) (b+t.1)) hd
  · intro u hu
    refine quiet_record J J' hp ?_
    intro a i j hi hj
    exact same_phase_quiet J J' A hz hr w t hp he hi hj u hu

end SFM.LiveProgress.Reset.Projection

namespace SFM.Prior.Control.MemoryAt.View
open Finset RestrictionAudit InformationCost LiveProgress
open EpochCounts (Grid)
open scoped Classical

variable {n : ℕ} {ι : Type} [Fintype ι] {s : Budget.Scale} {G : Grid s n}
    {g : Ground n} {X : ι → SetAt n} {b : ℕ}
    {A W A' : MemoryAt s G ι g} (P : View X b A W) (Q : View X b A' W)
    (h : Large s n)

theorem slot_quiet (w : Position G g) (he : A.piece X b w = A'.piece X b w) :
    P.slot h w = Q.slot h w := by
  have hb := P.same_birth Q
  have hr : P.slot h w = Reset.Projection.shelf (P.project Q hb) (P.resident Q hb h) g.labels w := by
    rcases A with ⟨⟨μ,_,_,_⟩,_,_,_⟩
    rcases A' with ⟨⟨μ',_,_,_⟩,_,_,_⟩
    change μ = μ' at hb
    subst μ'
    rfl
  refine hr.trans ?_
  exact Reset.Projection.quiet_shelf (P.project Q hb) Q.projection g.labels (Q.palette h)
    P.count Q.count (P.prior_identity Q hb) Q.identity w (P.same_position Q hb)
    (P.same_marks Q) (P.outside Q hb he)

end SFM.Prior.Control.MemoryAt.View
end
