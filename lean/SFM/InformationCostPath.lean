module

public import SFM.InformationCostLineage

/-!
# Birth chronology along a supported public transcript

At a work boundary the stored birth time is strictly earlier, names
a setup of the same ground, and uniquely identifies all intervening
ready visits. Every observed tag is bounded by its date plus one.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset RestrictionAudit InformationCost Movement Information
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} {H : Ground n → Type}
    {Ω Code A R Y B τ : Type} {S : List (SetAt n) → Type}
    [Fintype ι] [Fintype B]
    {P : Kernels.Problem Ω Code (SetAt n) A R Y S}
    {M : Macro ι (SetAt n) R Y B (Board T ι H) τ S}
    {π : Kernels.Law Ω ι} {I : ℕ → Node T ι H → Prop}
    {leaving : Node T ι H → Prop}

variable [Fintype R] {u : Stop (histories P M π)} {a : Point ι R B T}
    {r : Node T ι H} {g : Ground n} {b t : ℕ} {E : Epoch g ι} {d : H g}

def instant (P : Kernels.Problem Ω Code (SetAt n) A R Y S)
    (M : Macro ι (SetAt n) R Y B (Board T ι H) τ S)
    (π : Kernels.Law Ω ι) (t : ℕ) : Stop (histories P M π) :=
  ⟨fun _ => t,fun _ _ _ _ _ => rfl⟩

omit [Fintype R] in
theorem read_cases (P : Kernels.Problem Ω Code (SetAt n) A R Y S)
    (M : Macro ι (SetAt n) R Y B (Board T ι H) τ S)
    (π : Kernels.Law Ω ι) (t : ℕ) (a : Point ι R B T) :
    (∃ r, read P M π t a = Macro.start r) ∨
    (∃ p, (read P M π t a).data = .busy p) := by
  cases hd : (read P M π t a).data with
  | busy p => exact .inr ⟨p,rfl⟩
  | ready z =>
    refine .inl ⟨repack (read P M π t a) z,?_⟩
    unfold Macro.start repack
    dsimp only
    rw [← hd]

omit [Fintype R] in
theorem read_at {α : Type*} (idle : α) (f : Node T ι H → α)
    (hr : read P M π t a = Macro.start r) :
    M.readAt P π (blank T ι H) T idle f t a = f r := by
  unfold Macro.readAt
  rw [show M.node P π (blank T ι H) T t a = _ from hr]
  rfl

namespace Ordered
variable (V : Ordered P M π I leaving)
include V

theorem time (v : liveAt P M π u a r) : r.data.past.time = u.time a :=
  v.now_time (source T ι H) V.stores

theorem before (v : liveAt P M π u a r) (h : enabled r) : u.time a < T := by
  rcases v.time.eq_or_lt with he | ht
  · exact (V.terminal r (he ▸ v.invariant V.initial V.maintains) v.positive h).elim
  · exact ht

theorem path (v : liveAt P M π u a r) (h : r.data.stage = .work g b E d) :
    b < u.time a ∧
    (∃ q, read P M π b a = Macro.start q ∧ q.data.stage = .setup g) ∧
    ∀ j, b ≤ j → j < u.time a → ∀ q, read P M π j a = Macro.start q →
      Earlier leaving g b j E q := by
  let l := (List.ofFn a.2).take (u.time a)
  have ht : l.length = u.time a := by simp [l,v.time]
  obtain ⟨hb,⟨q,hq,hs⟩,hj⟩ :=
    (V.lineage l r v.state v.positive (ht.le.trans v.time)).2 _ _ _ _ h
  rw [ht] at hb
  unfold l at hq
  rw [List.take_take,min_eq_left hb.le] at hq
  refine ⟨hb,⟨q,hq,hs⟩,?_⟩
  intro j hjb hjt w hw
  apply hj j hjb (hjt.trans_eq ht.symm) w
  unfold l
  rw [List.take_take,min_eq_left hjt.le]
  exact hw

theorem tag_bound (v : liveAt P M π u a r) :
    (tagAt r).val ≤ u.time a + 1 := by
  unfold tagAt
  cases hs : r.data.stage with
  | work g b E d =>
    have hb := (V.path v hs).1
    exact le_trans (min_le_left (b+1) T) (by omega)
  | setup g =>
    rw [V.time v]
    exact min_le_left _ _
  | _ => exact Nat.zero_le _

theorem earlier (ha : 0 < (histories P M π).μ.p a) (ht : t ≤ T) :
    ((source T ι H).tag (read P M π t a)).val ≤ t + 1 := by
  rcases read_cases P M π t a with ⟨q,hq⟩ | ⟨p,hp⟩
  · rw [hq]
    exact V.tag_bound (u := instant P M π t) (r := q) (a := a) ⟨ha,ht,hq⟩
  · rw [Source.tag,hp]
    exact Nat.zero_le _

theorem current (v : liveAt P M π u a r) : dated (u.time a) r := by
  refine ⟨V.time v,V.tag_bound v,?_⟩
  intro j hj
  have he := v.owner (source T ι H) V.stores j hj.le
  have hn : ((source T ι H).now r).owner j = r.data.past.owner j := by
    simp [source,Source.now,Memory.put,V.time v,hj]
  rw [← hn,he]
  exact V.earlier v.support (hj.le.trans v.time)

end Ordered

end
end SFM.Prior.Control

