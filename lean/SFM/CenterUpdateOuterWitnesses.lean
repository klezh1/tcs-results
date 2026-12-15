module

public import SFM.CenterUpdateOuterNeighbors

/-!
# Turning a birth cluster into current dense witnesses

A witness on the support exterior can be compared with the endpoint's
nearby exterior neighbor using the greedy clear condition. Only the
small distinguished support is discarded.
-/

@[expose] public section
namespace SFM.CenterUpdate.Host.Epoch
open Finset Budget EpochCounts LiveProgress
open scoped Classical
noncomputable section

variable {V L Ω : Type} [Fintype V] [Fintype L] [Fintype Ω] {s : Scale} {n : ℕ}
    {E : Host.Epoch s n V L Ω} {R T : E.Row} {Z : Finset V}

namespace Watch
variable (W : E.Watch R T Z)


theorem moves_together {i u l : V} (hu : u ∈ W.current.G.outside E.slot)
    (hl : l ∈ W.current.G.outside E.slot) (hb : W.current.birth.d i u ≤ s.p (-960000)/64)
    (ha : |W.current.birth.p i - W.current.birth.p l| ≤ 18*s.p (-960000)/64) :
    |W.current.now.p i - W.current.now.p l| ≤ s.p (-960000)/2 := by
  have hh : |W.current.birth.p u - W.current.birth.p l| ≤ 19*s.p (-960000)/64 := by
    have hp := W.current.birth.p_gap i u
    rw [abs_sub_comm] at hp
    linarith only [ha,hb,hp,
      abs_sub_le (W.current.birth.p u) (W.current.birth.p i) (W.current.birth.p l)]
  have hs := W.nearby_slot hu hl (hh.trans (by linarith only [s.nn (-960000)]))
  have hf := (W.current.birth.fresh_range W.current.now W.current.fresh (xi_small s) i u).2
  have h₁ := (W.current.now.p_gap i u).trans hf
  have h₂ : |W.current.now.p u - W.current.now.p l| ≤ 19*s.p (-960000)/64 + s.p (-960000)/32 := by
    rw [sub_sub_sub_comm] at hs
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp hs).1,(abs_le.mp hs).2,(abs_le.mp hh).1,(abs_le.mp hh).2]
  linarith only [hb,h₁,h₂,abs_sub_le (W.current.now.p i) (W.current.now.p u)
    (W.current.now.p l),s.nn (-960000)]

theorem retained_count (U : Finset V) (hc : s.p 31680000 ≤ U.card) :
    (s.n / s.p 320000)/2 ≤ ((U \ (W.current.G.outside E.slot)ᶜ).card : ℝ) := by
  have hm : s.n / s.p 320000 = s.p 31680000 := by
    rw [div_eq_iff (s.positive _).ne',s.mul,← s.unit]
    rfl
  rw [hm]
  let C := (W.current.G.outside E.slot)ᶜ
  have he : ((U \ C).card : ℝ) + ((U ∩ C).card : ℝ) = U.card := by
    rw [← Nat.cast_add,card_sdiff_add_card_inter]
  have hb : ((U ∩ C).card : ℝ) ≤ s.p 1919984 :=
    (Nat.cast_le.mpr (card_le_card inter_subset_right)).trans W.slot_size
  change _ ≤ ((U \ C).card : ℝ)
  linarith only [hc,he,hb,s.step_le (show (1919984:ℤ) < 31680000 by decide),s.nn 1919984]

theorem witnesses {i j : V} {D : ℝ} (h : W.current.Hard E.slot i j D) :
    ∃ S : Finset V, Movement.Witnesses (s.p (-960000)) W.current.now.p i j S ∧
      (s.n / s.p 320000)/2 ≤ (S.card : ℝ) := by
  obtain ⟨⟨u,hu,hi⟩,⟨v,hv,hj⟩⟩ := W.neighbors h
  obtain ⟨U,hn,hU⟩ := W.cluster h
  refine ⟨_,?_,W.retained_count U hn⟩
  intro l hl
  obtain ⟨hm,hc⟩ := mem_sdiff.mp hl
  have he : l ∈ W.current.G.outside E.slot := not_not.mp (fun ht => hc (mem_compl.mpr ht))
  refine ⟨W.moves_together hu he hi ?_,W.moves_together hv he hj ?_⟩
  · linarith only [hU l hm,s.nn (-960000)]
  · have h₀ := W.near_means h
    rw [abs_sub_comm] at h₀
    linarith only [h₀,hU l hm,abs_sub_le (W.current.birth.p j) (W.current.birth.p i)
      (W.current.birth.p l)]

end Watch
end
end SFM.CenterUpdate.Host.Epoch
