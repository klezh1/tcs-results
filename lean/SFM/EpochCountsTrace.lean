module

public import SFM.EpochCountsInstructions

/-!
# Induction on the work visits of an individual execution

Between consecutive public boundaries every strict intermediate letter
belongs to one committed batch. The induction below uses the same row
and transcript as all conditional checks, and carries data through
these intermediate times without a new visit.
-/

@[expose] public section
namespace SFM.Prior.Control.Program
open Finset Budget Movement Resample RestrictionAudit InformationCost Information
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι I J B : Type} [Fintype ι] [Fintype I] [Fintype B]
  {H : Ground n → Type} {s : Scale} {D : Grid s n}
  {M : Kernels.Menu (SetAt n) I J}

abbrev Here (F : Program T ι B H M) (π : Input n ι) (a : Point ι (Reply I) B T)
    (t : ℕ) (u : Node T ι H) :=
  liveAt (P M) (F.run π) π (instant _ _ _ t) a u

def Busy (F : Program T ι B H M) (π : Input n ι) (a : Point ι (Reply I) B T)
    (t u : ℕ) :=
  ∀ j, t < j → j < u → ∃ p, (read (P M) (F.run π) π j a).data = .busy p

variable {F : Program T ι B H M} {A : Review T ι H} {π : Input n ι}
   {a : Point ι (Reply I) B T} {t : ℕ} {u : Node T ι H}

theorem trace (Z : ℕ → Node T ι H → Prop)
    (hz : Z 0 (State.initial π (blank T ι H)))
    (step : ∀ j, j < T → ∀ r, F.Here π a j r → Z j r → ∀ l, (F r).supports π r l →
      F.Busy π a j (j+l.length) → F.Here π a (j+l.length) ((F r).finish π r l) →
      Z (j+l.length) ((F r).finish π r l))
    (v : F.Here π a t u) : Z t u := by
  let W := List.ofFn a.2
  have hlen : W.length = T := List.length_ofFn
  let z := blank T ι H
  let M' := F.run π
  let R := fun (l : Tape I B) r => l.length ≤ T → W.take l.length = l → Z l.length r
  have hv : t ≤ T := v.time
  have hl : (W.take t).length = t := by rw [List.length_take,hlen,min_eq_left hv]
  suffices R (W.take t) u by
    dsimp only [R] at this
    rw [hl] at this
    exact this hv rfl
  refine M'.boundaries (P M) π z R (fun _ _ => hz) ?_ _ _ v.state v.positive
  intro l r hr ih hp w hw hx ht he
  rw [List.length_append] at ht he ⊢
  have hw' : 0 < w.length := hw.symm ▸ (Nat.succ_pos _)
  have hj : l.length < T := by omega
  have take (j : ℕ) (hj : j ≤ l.length + w.length) : W.take j = (l ++ w).take j := by
    rw [← he,List.take_take,min_eq_left hj]
  have hl' : W.take l.length = l := by
    rw [take _ (Nat.le_add_right l.length w.length),
      List.take_append_of_le_length le_rfl,List.take_length]
  have hh := (M'.inspect_ready (P M) π z l r hr hp w hx hw.le).2.2 hw
  have hv' : F.Here π a l.length r := by
    refine ⟨v.support,hj.le,?_⟩
    change M'.here _ _ _ (W.take l.length) = _
    rw [hl',hr]
  have hv'' : F.Here π a (l.length+w.length) ((F r).finish π r w) := by
    refine ⟨v.support,ht,?_⟩
    change M'.here _ _ _ (W.take (l.length+w.length)) = _
    rw [he]
    exact hh
  refine step _ hj r hv' (ih hj.le hl') w ⟨hw,hv''.positive⟩ ?_ hv''
  intro k hk hk'
  have he' : W.take k = l ++ w.take (k-l.length) := by
    rw [take _ hk'.le,List.take_append,List.take_of_length_le hk.le]
  have hpos := M'.supported_take (P M) π z l w hx (k-l.length)
  have he'' : (w.take (k-l.length)).length = k-l.length := by
    rw [List.length_take,min_eq_left (by omega)]
  change ∃ p, (M'.here _ _ _ (W.take k)).data = .busy p
  rw [he']
  exact (M'.inspect_ready (P M) π z l r hr hp _ hpos (by omega)).2.1 (by omega) (by omega)

namespace Valid
variable (v : F.Valid A s π) (w : F.Here π a t u)
include v w

theorem at_node : A.invariant s π t u := w.invariant v.start.1 v.maintains

theorem instructions {ρ : Access D ι H} (h : F.Records A π ρ) (ht : t < T) :
    Instructions ρ π u w.positive (F u) :=
  h _ ht u (v.at_node w) w.positive

end Valid
end
end SFM.Prior.Control.Program
