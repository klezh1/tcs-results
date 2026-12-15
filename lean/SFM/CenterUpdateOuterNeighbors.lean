module

public import SFM.CenterUpdateOuterQuiet

/-!
# Finding shallow neighbors and a nearby birth cluster

A direct pair outside the regular regime must use the shortcut
in the distinguished one-support metric. Each endpoint is thus
close to an exterior vertex. The coefficient in the frozen offset
is attached to a possibly different representative, whose birth mean
is within the rejection error.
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

theorem narrow (E : Host.Epoch s n V L Ω) : 1024 * s.p (-960001) ≤ s.p (-960000) := by
  have hx := clock_huge n
  have hh : 1024 ≤ s.p 1 :=
    (hx.trans (le_self_pow₀ ((show (1:ℝ) ≤ 1024 by norm_num).trans hx)
      (by decide : 4 ≠ (0:ℕ)))).trans E.poly
  exact (mul_le_mul_of_nonneg_right hh (s.nn _)).trans_eq (s.mul _ _)

theorem birth_neighbor {i u : V} (h : W.current.reset.raw i u ≤ s.p (-960001)) :
    W.current.birth.d i u ≤ s.p (-960000) / 64 := by
  have hh := W.current.birth.birth_raw W.current.reset W.current.base_fresh (xi_small s)
    W.current.base_mass i u
  linarith only [hh,h,s.mono (show (-31360000:ℤ) ≤ -960001 by decide),narrow E,
    s.nn (-960001)]

variable {i j : V} {D : ℝ} (h : W.current.Hard E.slot i j D)

include h

theorem neighbors :
    (∃ u ∈ W.current.G.outside E.slot, W.current.birth.d i u ≤ s.p (-960000)/64) ∧
    (∃ v ∈ W.current.G.outside E.slot, W.current.birth.d j v ≤ s.p (-960000)/64) := by
  let a := W.current.G.available E.slot
  let δ := Sparse.depth _ a W.current.reset.raw
  have ha : Boost.M W.current.G E.slot i j = δ i + δ j := by
    have hmin := h.shallow
    change min (W.current.reset.raw i j) (δ i + δ j) < W.current.reset.raw i j at hmin
    exact min_eq_right ((min_lt_iff.mp hmin).resolve_left (lt_irrefl _)).le
  have hb := h.thin
  rw [ha] at hb
  have hn (x : V) : 0 ≤ δ x := Sparse.depth_nn a W.current.reset.raw_pseudo x
  obtain ⟨u,hu,he⟩ := exists_mem_eq_inf' a (W.current.reset.raw i)
  obtain ⟨v,hv,hf⟩ := exists_mem_eq_inf' a (W.current.reset.raw j)
  exact ⟨⟨u,hu,W.birth_neighbor (he.ge.trans ((le_add_of_nonneg_right (hn j)).trans hb))⟩,
    ⟨v,hv,W.birth_neighbor (hf.ge.trans ((le_add_of_nonneg_left (hn i)).trans hb))⟩⟩

theorem near_means :
    |W.current.birth.p i - W.current.birth.p j| ≤ s.p (-960000)/64 := by
  have hh := W.current.q_birth i
  rw [abs_sub_comm] at hh
  linarith only [abs_sub_le (W.current.birth.p i) (W.current.q i) (W.current.birth.p j),
    abs_sub_le (W.current.q i) (W.current.q j) (W.current.birth.p j),hh,W.current.q_birth j,
    h.close,h.small,narrow E,s.mono (show (-15872001:ℤ) ≤ -960002 by decide),
    s.mono (show (-31360000:ℤ) ≤ -960002 by decide),s.step_le (show (-960002:ℤ) < -960001 by decide),
    s.nn (-960002)]

theorem cluster :
    ∃ U : Finset V, s.p 31680000 ≤ U.card ∧
      ∀ l ∈ U, |W.current.birth.p i - W.current.birth.p l| ≤ 17*s.p (-960000)/64 := by
  let a := W.current.reset.rep W.current.priority i
  have h₁ : W.current.birth.d i a ≤ s.p (-960000)/64 :=
    W.birth_neighbor ((W.current.reset.rep_zero W.current.priority i).le.trans (s.nn _))
  have h₂ := W.current.birth.p_gap i a
  rcases Density.populated s E.first E.B.free a with hc | ⟨U,_,hc,hs⟩
  · exact False.elim (h.low.not_ge hc)
  refine ⟨U,hc,fun l hl => ?_⟩
  have h₃ : |W.current.birth.p a - W.current.birth.p l| ≤ s.p (-960000)/4 := hs l hl
  linarith only [h₁,h₂,h₃,
    abs_sub_le (W.current.birth.p i) (W.current.birth.p a) (W.current.birth.p l)]

end Watch
end
end SFM.CenterUpdate.Host.Epoch
