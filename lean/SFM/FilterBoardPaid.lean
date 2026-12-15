module

public import SFM.FilterSliceMoves
public import SFM.FilterSliceLoss
public import SFM.InformationCostBoardPaid

/-!
# Local filter instructions imply the board's physical payment property

The proof constructs the public ordinal slots at each actual birth,
charges each initial deletion at its first quiet check and every later
deletion at the responsible decision. No probability or future-history
test is required of the local instruction table.
-/

@[expose] public section
namespace SFM.Prior.Control.Program
open Finset Budget RestrictionAudit InformationCost Information Movement Resample
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} {H : Ground n → Type}
    {I J B : Type} [Fintype ι] [Fintype I] [Fintype B]
    {M : Kernels.Menu (SetAt n) I J}
    {F : Program T ι B H M} {π : Input n ι}
    {s : Scale} {A : Review T ι H} {D : FilterAccess ι H}
    {forecast : Node T ι H → ι → Prop}

theorem Valid.paid (V : F.Valid A s π) (C : F.Filtered A s π D forecast)
    (sep : ∀ t < T, ∀ r, A.invariant s π t r → ∀ hr : r.positive, ∀ g,
      r.data.stage = .setup g →
        g.Separated (RestrictionAudit.distance (r.rows hr) (target π)) (s.p (-32000032))) :
    Paid (P M) (F.run π) π (fun u => (F u).leaving) (bits (target π)) s
      (fun r => (F r).first) (fun r => (F r).sweeping) forecast := by
  intro e a r v g h W
  let Z : F.Slice π e := ⟨a,r,g,v,h⟩
  have ht := V.ordered.before v (by simp [enabled,h])
  have hs : Z.Separated s := sep _ ht r (v.invariant V.start.1 V.maintains) v.positive g h
  refine (Z.moves V C hs).rules W rfl ?_ ?_ ?_
  · intro x _ j he
    exact (((F.log π).first _ _ _).mp he).1.1
  · intro x _ h₀
    exact (h₀ (Z.initial_kept x)).elim
  · intro t ht x hx hk hn
    exact Z.loss V C ht hx hk hn

end
end SFM.Prior.Control.Program
