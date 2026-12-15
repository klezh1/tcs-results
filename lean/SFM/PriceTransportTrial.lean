module

public import SFM.PriceTransportRepeat
public import SFM.PriceTransportCollect
public import SFM.PriceTransportEnvelope

/-!
# One trial of the absolute transport sampler

We can condition arbitrary local calibration laws on the common
phase. The phase is selected with integral weights. A deterministic
envelope bounds the total cap on the event of successful local
calibration. This gives both a one-half cost tail and an independent
bound on calibration failure, without any independence assumptions
within a single trial.
-/

@[expose] public section
namespace SFM.PriceTransport
open Finset SlabSlack MeasuredSample
open scoped Classical
noncomputable section

theorem quarter {J : Type} {ν : SlabSlack.Law J} (g : J → ℝ)
    (hn : ∀ j ∈ ν.support, 0 ≤ g j) {x : ℝ} (he : ν.mean g ≤ x) :
    ν.mean (fun j => if 4*x < g j then 1 else 0) ≤ 1/4 := by
  have hm : 0 ≤ ν.mean g := sum_nonneg fun j hj => mul_nonneg (ν.nonneg j hj) (hn j hj)
  rcases (hm.trans he).eq_or_lt with hz | hp
  · have h0 : ν.mean g = 0 := le_antisymm (he.trans hz.ge) hm
    have hw : ∀ j ∈ ν.support, ν.prob j * g j = 0 :=
      (sum_eq_zero_iff_of_nonneg
        (fun j hj => mul_nonneg (ν.nonneg j hj) (hn j hj))).mp h0
    have hzero : ν.mean (fun j => if 4*x < g j then 1 else 0) = 0 := by
      apply sum_eq_zero
      intro j hj
      dsimp only
      split
      · next h =>
        have hpos : 0 < g j := by linarith
        rw [(mul_eq_zero.mp (hw j hj)).resolve_right hpos.ne', zero_mul]
      · exact mul_zero _
    rw [hzero]
    norm_num
  · apply (mul_le_mul_iff_right₀ (show 0 < 4*x by positivity)).mp
    rw [show 4*x*(1/4) = x by ring]
    refine le_trans ?_ he
    unfold Law.mean
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (ν.nonneg j hj)
    dsimp only
    split
    · next h => rw [mul_one]; exact h.le
    · rw [mul_zero]; exact hn j hj

namespace Trial
variable {α J : Type} {Y : J → Type}
    (μ : SlabSlack.Law J) (E : ∀ j, History α → Y j → Prop) (v : ∀ j, Goal α (Y j))
    (P : ∀ j, Table α → Y j → Prop) (c : ∀ j, Y j → Table α → ℝ)

def once : Goal α (Σ j, Y j) :=
  fun f g => (Choice.rounded μ).mean fun j => v j f (fun y => g ⟨j,y⟩)

def paid (h : History α) (a : Σ j, Y j) := a.1 ∈ μ.support ∧ E a.1 h a.2
def good (f : Table α) (a : Σ j, Y j) := P a.1 f a.2
def cost (a : Σ j, Y j) := c a.1 a.2

def select (r : ℕ) := Repeat.best (once μ v) (cost c) r

variable [Fintype α] [DecidableEq α] {E v} {q b : ℕ} {h : History α}
    (hv : ∀ j ∈ μ.support, Timed h q b (Ticket (E j)) (v j))

include hv

theorem timed :
    Timed h q (b+μ.support.card) (Ticket (paid μ E)) (once μ v) := by
  refine Choice.timed_rounded μ (v := fun j f (g : (Σ j, Y j) → ℝ) => v j f (fun y => g ⟨j,y⟩)) ?_
  exact fun j hj => Ticket.map (hv j hj) (Sigma.mk j) (fun _ _ _ hy => ⟨hj,hy⟩)

variable (hc : ∀ j ∈ μ.support, ∀ l y, E j l y → Measured l (c j y))

include hc in
theorem timed_select (r : ℕ) :
    Timed h ((r+1)*q) ((r+1)*(b+μ.support.card)) (Ticket (paid μ E)) (select μ v c r) :=
  Repeat.timed (cost c) (timed μ hv) (fun l a ha => hc a.1 ha.1 l a.2 ha.2) r

variable {f : Table α} (hf : IsSubmodular f) {δ : ℝ}
    (hδ : ∀ j ∈ μ.support, v j f (miss (P j f)) ≤ δ)

omit hv [Fintype α] [DecidableEq α] in
include hδ in
theorem failure : once μ v f (miss (good P f)) ≤ δ :=
  ((Choice.rounded μ).mono (g := fun _ => δ) hδ).trans_eq ((Choice.rounded μ).mean_const _)

include hf hδ

theorem accuracy (r : ℕ) :
    select μ v c r f (miss (good P f)) ≤ ((r : ℝ)+1) * δ :=
  (Repeat.union_best (cost c) (Ticket.expectation (timed μ hv) hf) r
    (miss_nonneg _)).trans (mul_le_mul_of_nonneg_left (failure μ P hδ) (by positivity))

theorem cheap {a : J → ℝ} {x : ℝ}
    (hn : ∀ j ∈ μ.support, 0 ≤ a j) (hx : (Choice.rounded μ).mean a ≤ x)
    (ha : ∀ j ∈ μ.support, ∀ l y, E j l y → P j f y → c j y f ≤ a j)
    (hs : δ ≤ 1/4) :
    once μ v f (Selection.bad (cost c) f (4*x)) ≤ 1/2 := by
  let l (j : J) := if 4*x < a j then (1 : ℝ) else 0
  calc
    _ ≤ (Choice.rounded μ).mean (fun j => l j + δ) := by
      refine (Choice.rounded μ).mono ?_
      intro j hj
      have e := Ticket.expectation (hv j hj) hf
      refine (e.mono (k := fun y => l j + miss (P j f) y) ?_).trans ?_
      · rintro y ⟨t,hy⟩
        change (if 4*x < c j y f then (1 : ℝ) else 0) ≤ _
        by_cases hp : P j f y
        · have hle := ha j hj t y (Ticket.get hy) hp
          simp only [miss,hp,↓reduceIte,add_zero,l]
          split_ifs <;> linarith
        · simp only [miss,hp,↓reduceIte,l]
          split_ifs <;> norm_num
      · rw [e.add,e.const]
        exact add_le_add le_rfl (hδ j hj)
    _ ≤ _ := by
      rw [Law.mean_add,Law.mean_const]
      have hl : (Choice.rounded μ).mean l ≤ 1/4 := quarter (ν := Choice.rounded μ) a hn hx
      linarith only [hl,hs]

theorem guarantee (r : ℕ) {a : J → ℝ} {x : ℝ}
    (hn : ∀ j ∈ μ.support, 0 ≤ a j) (hx : (Choice.rounded μ).mean a ≤ x)
    (ha : ∀ j ∈ μ.support, ∀ l y, E j l y → P j f y → c j y f ≤ a j)
    (hs : δ ≤ 1/4) :
    select μ v c r f (Selection.bad (cost c) f (4*x)) ≤ (1/2)^(r+1) :=
  Repeat.tail (cost c) (Ticket.expectation (timed μ hv) hf) r
    (cheap μ P c hv hf hδ hn hx ha hs)

end Trial
end
end SFM.PriceTransport
