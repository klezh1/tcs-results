module

public import SFM.InformationCostBoard

/-!
# Reconstructing a work epoch from local continuation rules

Induction is over completed batches. A strict interior tick of a
batch is busy, so the chronology includes every earlier ready visit,
even with variable positive batch lengths.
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

def Earlier (leaving : Node T ι H → Prop) (g : Ground n) (b j : ℕ)
    (E : Epoch g ι) (q : Node T ι H) : Prop :=
  ¬leaving q ∧ ((j = b ∧ q.data.past.time = j ∧ q.data.stage = .setup g) ∨
    (b < j ∧ ∃ E' d', q.data.stage = .work g b E' d' ∧ ∀ i, E.keep i → E'.keep i))

omit [Fintype ι] in
theorem Earlier.mono {g : Ground n} {b j : ℕ} {E E' : Epoch g ι} {q : Node T ι H}
    (h : Earlier leaving g b j E q) (hk : ∀ i, E'.keep i → E.keep i) :
    Earlier leaving g b j E' q := by
  refine ⟨h.1,?_⟩
  rcases h.2 with h | ⟨hj,F,d,hs,hf⟩
  · exact .inl h
  · exact .inr ⟨hj,F,d,hs,fun i hi => hf i (hk i hi)⟩

omit [Fintype ι] in
theorem Earlier.active {g : Ground n} {b j : ℕ} {E : Epoch g ι} {q : Node T ι H}
    (h : Earlier leaving g b j E q) :
    enabled q ∧ tagAt q = tag T b ∧ ∀ i, E.keep i → ¬excluded q i := by
  rcases h.2 with ⟨rfl,ht,hs⟩ | ⟨_,F,d,hs,hf⟩
  · simp [enabled,tagAt,excluded,hs,ht]
  · simpa [enabled,tagAt,excluded,hs] using hf

def Lineage (P : Kernels.Problem Ω Code (SetAt n) A R Y S)
    (M : Macro ι (SetAt n) R Y B (Board T ι H) τ S)
    (π : Kernels.Law Ω ι) (leaving : Node T ι H → Prop)
    (l : List (Letter R B)) (r : Node T ι H) : Prop :=
  ∀ g b E d, r.data.stage = .work g b E d →
    b < l.length ∧
    (∃ q, M.here P π (blank T ι H) (l.take b) = Macro.start q ∧ q.data.stage = .setup g) ∧
    ∀ j, b ≤ j → j < l.length → ∀ q,
      M.here P π (blank T ι H) (l.take j) = Macro.start q → Earlier leaving g b j E q

namespace Ordered
variable (V : Ordered P M π I leaving)
include V

theorem lineage (l : List (Letter R B)) (r : Node T ι H)
    (hl : M.here P π (blank T ι H) l = Macro.start r) (hr : r.positive) :
    l.length ≤ T → I l.length r ∧ Lineage P M π leaving l r := by
  refine M.boundaries P π (blank T ι H) (fun u a => u.length ≤ T → I u.length a ∧ Lineage P M π leaving u a)
    (fun _ => ⟨V.initial,by intro g b E d h; cases h⟩) ?_ l r hl hr
  intro u a hu ih ha w hw hv hfull
  rw [List.length_append] at hfull
  have hpos : 0 < w.length := hw.symm ▸ (Nat.succ_pos _)
  have he := (M.inspect_ready P π (blank T ι H) u a hu ha w hv hw.le).2.2 hw
  have hp : ((M.offer a ha).finish P π.sample a w).positive := by rw [he] at hv; exact hv
  have ht : u.length < T := by omega
  specialize ih ht.le
  refine ⟨by rw [List.length_append]; exact
      (V.maintains _ ht a ih.1 ha).2 w hw (fun h => h.elim) hp,?_⟩
  intro g b E d hstage
  have htime : a.data.past.time = u.length :=
    ((source T ι H).replay P M π (blank T ι H) V.stores u a hu ha).1
  obtain ⟨hn,hprev⟩ := V.follows _ ht a ih.1 ha w hw hp g b E d hstage
  have hx : b ≤ u.length ∧
      (∃ q, M.here P π (blank T ι H) (u.take b) = Macro.start q ∧ q.data.stage = .setup g) ∧
      ∀ j, b ≤ j → j ≤ u.length → ∀ q,
        M.here P π (blank T ι H) (u.take j) = Macro.start q → Earlier leaving g b j E q := by
    rcases hprev with ⟨hs,hb⟩ | ⟨F,d',hs,hk⟩
    · have hb' := hb.trans htime
      refine ⟨hb'.le,⟨a,by rw [hb',List.take_length,hu],hs⟩,?_⟩
      intro j hj hj' q hq
      have hjj : j = u.length := by omega
      rw [hjj,List.take_length] at hq
      obtain rfl := Macro.start_inj (hu.symm.trans hq)
      exact ⟨hn,.inl ⟨by omega,htime.trans hjj.symm,hs⟩⟩
    · obtain ⟨hb,hborn,hprior⟩ := ih.2 g b F d' hs
      refine ⟨hb.le,hborn,?_⟩
      intro j hj hj' q hq
      rcases hj'.eq_or_lt with rfl | hj'
      · rw [List.take_length] at hq
        obtain rfl := Macro.start_inj (hu.symm.trans hq)
        exact ⟨hn,.inr ⟨hb,F,d',hs,hk⟩⟩
      · exact (hprior j hj hj' q hq).mono hk
  refine ⟨by rw [List.length_append]; omega, by
    rw [List.take_append_of_le_length hx.1]; exact hx.2.1,?_⟩
  intro j hj hj' q hq
  by_cases hk : j ≤ u.length
  · rw [List.take_append_of_le_length hk] at hq
    exact hx.2.2 j hj hk q hq
  rw [List.length_append] at hj'
  rw [List.take_append,List.take_of_length_le (le_of_not_ge hk)] at hq
  have hv' := M.supported_take P π (blank T ι H) u w hv (j - u.length)
  have hw' : (w.take (j - u.length)).length = j - u.length := by
    rw [List.length_take,min_eq_left (by omega)]
  obtain ⟨p,hp'⟩ :=
    (M.inspect_ready P π (blank T ι H) u a hu ha _ hv' (by omega)).2.1 (by omega) (by omega)
  rw [hq] at hp'
  cases hp'

end Ordered

end
end SFM.Prior.Control
