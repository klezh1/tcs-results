module

public import SFM.BaseFieldContactAt

/-!
# Single-sided probes need few leaders

If a region held enough current leaders, their distinct birth names
would certify the dense condition at the exact reset representative
used by the contact. Its price coefficient would be minimal.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset
open Finset CenterUpdate BaseField BaseField.Windows FilterMesh
open scoped Classical
noncomputable section

variable {V Ω σ κ α β : Type} [Fintype V] [Fintype Ω] [Fintype κ]
  {s : Budget.Scale} (H : Current s V Ω σ κ) {n d : ℕ}

def Crowded := ∀ (U : Finset V), (∀ i ∈ U, H.live i) → s.p 31680000 ≤ U.card →
  ∀ x, (∀ i ∈ U, |H.birth.p x - H.birth.p i| ≤ s.p (-960000)/20) →
    H.coeff.a x = s.p (-16000256)

theorem crowded_at {L : Type} [Fintype L] {E : Host.Epoch s n V L Ω}
    {R T : E.Row} {Z : Finset V} (W : E.Watch R T Z) : Crowded W.current := by
  intro U hu hc x hh
  have hd : E.first.p x ∈ Density.dense s E.first E.B.free := by
    refine ⟨U,?_,hc,hh⟩
    intro i hi
    have he := W.current.interior (hu i hi)
    exact E.B.included i
      (fun h => he.1 ((congrArg W.current.birth.p h).trans W.current.bits₀.ordinary.1))
      (fun h => he.2 ((congrArg W.current.birth.p h).trans W.current.bits₀.ordinary.2))
  have hn : |E.first.p x - E.first.p x| ≤ s.p (-960000) / 10 := by
    rw [sub_self,abs_zero]
    exact div_nonneg (s.nn _) (by norm_num)
  change Density.coeff s (Density.dense s E.first E.B.free) (E.first.p x) = _
  rw [Density.coeff, Density.ramp_near s hd hn, mul_zero,Real.exp_zero,mul_one]

private theorem crowded_gap {i j : V} {h : ℝ} {l : ℤ} (hw : h ≤ 2 * s.p (-15871935))
    (hi : inside h l (H.q i)) (hj : inside h l (H.q j)) :
    |H.birth.p (H.reset.rep H.priority i) - H.birth.p j| ≤ s.p (-960000)/20 := by
  have hd : |H.q i - H.q j| ≤ 2*h := by
    unfold inside lo BaseField.Windows.hi at hi hj
    refine abs_sub_le_iff.mpr ?_
    constructor <;> linarith only [hi.1,hi.2,hj.1,hj.2]
  have he := rep_near H i
  rw [abs_sub_comm] at he
  have hu : |H.birth.p (H.reset.rep H.priority i) - H.birth.p j| ≤ 16 * s.p (-15871935) := by
    linarith only [he,hd,hw,H.q_birth j,s.mono (show (-31360000:ℤ) ≤ -15871935 by decide),
      abs_sub_le (H.birth.p (H.reset.rep H.priority i)) (H.q i) (H.birth.p j),
      abs_sub_le (H.q i) (H.q j) (H.birth.p j)]
  linarith only [hu,s.nn (-15871935),
    s.step_le (show (-15871935:ℤ) < -960001 by decide),
    s.step_le (show (-960001:ℤ) < -960000 by decide)]

namespace Design

variable {H} [Fintype σ] [DecidableEq V] {k : κ}
  [Fintype α] [DecidableEq α] {R : Design H k n d} {P : H.Active α}
  [LinearOrder β] {r : α ↪ β} {A : Frame P.layout r (scale P k) Ω}
  {w : Window V d} {Z : R.offerAt P A w}
  {j : ContactIndex n} {a : ℝ} (C : R.Contact P A w Z j a)
include C

theorem Contact.sparse (h : Crowded H) (hm : ¬ Two s a (contactScale j)) (S : Finset P.Index)
    (hh : ∀ i ∈ S, inside (FilterMesh.width w.1) w.2 (P.layout.q i)) :
    S.card ≤ ⌈s.p 31680000⌉₊ := by
  by_contra! hcard
  let e : P.Index ↪ V := ⟨P.mark,P.injective.comp P.leader_injective⟩
  have hc : s.p 31680000 ≤ ((S.map e).card : ℝ) := by
    rw [card_map]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hcard.le)
  have hu : ∀ x ∈ S.map e, H.live x := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact P.representative i
  obtain ⟨i,hi,ha⟩ := C.witness
  have hin := R.field_inside P A (fun _ : Unit => w) (fun _ => Z) () (Or.inl hi)
  have hw := width_bound R.room C.hi ((s.nn _).trans C.lower) C.upper C.price
  have he : coeff H (P.mark i) = s.p (-16000256) := by
    refine h (S.map e) hu hc _ ?_
    intro x hx
    obtain ⟨l,hl,rfl⟩ := mem_map.mp hx
    exact crowded_gap H hw hin (hh l hl)
  exact hm (.inr (by linarith only [ha,he,s.nn (-16000256)]))

end Design
end
end SFM.LiveProgress.Reset

