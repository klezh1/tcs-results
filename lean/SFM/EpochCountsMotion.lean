module
public import SFM.EpochCountsMarking

/-!
# The motion part of the marking rule

Selection against the signed displacement uses all unfixed pairs. By
construction a pair cannot be selected at birth. Thus disjoint epoch
intervals alone suffice for applying the global matching theorem.
-/

@[expose] public section
namespace SFM.EpochCounts.Marking.Program
open Finset Movement Resample Information Ticks Ticks.History Budget
open scoped Classical
noncomputable section

variable {Ω T L E : Type*} [Fintype Ω] {H : History Ω T} {N n : ℕ}
   {U : Schedule H L E N} (P : Program U) (s : Scale) (X : L → Ω → Bool) (z : Bool → L)

theorem paid {a : Ω} {e : E} {p : MatchedPair L}
    (hp : p ∈ P.selected s X z e .drift a) :
    p.birth = (U.born e).time a ∧ p.birth < p.chosen ∧ p.chosen ≤ (U.finish e).time a ∧
    s.p (-32000032) ≤ (H.frame X p.birth a).d p.left p.right ∧
    s.p (-960000) * (H.frame X p.birth a).d p.left p.right <
      |(H.frame X p.chosen a).b p.left p.right - (H.frame X p.birth a).b p.left p.right| := by
  obtain ⟨ht,hb,_,hd,hm⟩ := P.receipt s X z hp
  obtain ⟨hu,hv⟩ := P.when_on _ _ _ ht
  have hd' : s.p (-32000032) ≤ (H.frame X p.birth a).d p.left p.right := by
    rw [hb,U.birth_d X]
    exact hd
  have hh : s.p (-960000) * (H.frame X p.birth a).d p.left p.right <
      |(H.frame X p.chosen a).b p.left p.right - (H.frame X p.birth a).b p.left p.right| := by
    rw [hb,U.birth_d X,U.birth_b X,H.frame_b]
    exact hm
  refine ⟨hb,lt_of_le_of_ne (hb.le.trans hu) ?_,hv,hd',hh⟩
  intro he
  rw [← he,sub_self,abs_zero] at hh
  exact (mul_nonneg (s.nn _) ((s.nn _).trans hd')).not_gt hh

variable [Fintype E]

def motion (a : Ω) := univ.biUnion fun e => P.selected s X z e .drift a

theorem matching (a : Ω) : EpochMatching (P.motion s X z a) := by
  constructor
  · intro p hp q hq h
    obtain ⟨e,_,hp⟩ := mem_biUnion.mp hp
    obtain ⟨f,_,hq⟩ := mem_biUnion.mp hq
    obtain ⟨he,_,he',_⟩ := P.paid s X z hp
    obtain ⟨hf,hf',hf'',_⟩ := P.paid s X z hq
    by_contra! hn
    have hh := U.intervals.disjoint q.birth a e f
      ⟨he.ge.trans h.le,hn.trans_le he'⟩ ⟨hf.ge,hf'.trans_le hf''⟩
    rw [he,hf,hh] at h
    exact lt_irrefl _ h
  · intro p hp q hq h i hi hj
    obtain ⟨e,_,hp⟩ := mem_biUnion.mp hp
    obtain ⟨f,_,hq⟩ := mem_biUnion.mp hq
    obtain ⟨he,he',he'',_⟩ := P.paid s X z hp
    obtain ⟨hf,hf',hf'',_⟩ := P.paid s X z hq
    have hh := U.intervals.disjoint q.birth a e f
      ⟨he.ge.trans h.le,h.symm.trans_lt (he'.trans_le he'')⟩ ⟨hf.ge,hf'.trans_le hf''⟩
    subst f
    exact P.chosen_eq s X z hp hq hi hj

theorem moved (hn : s.n = (n:ℝ)) (a : Ω) (p : MatchedPair L)
    (hp : p ∈ P.motion s X z a) :
    H.Moved X N (1 / (n:ℝ)^3) (s.p (-960000)) a p := by
  obtain ⟨e,_,hp⟩ := mem_biUnion.mp hp
  obtain ⟨_,hb,he,hd,hm⟩ := P.paid s X z hp
  exact ⟨hb.le,he.trans (U.intervals.last _ _),(Schedule.lower s hn).trans hd,hm⟩

end
end SFM.EpochCounts.Marking.Program
