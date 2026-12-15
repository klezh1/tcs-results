module

public import SFM.MeasuredSampleBuilds

/-!
# Continuing arbitrary measured experiments

A paid form returned at a leaf can be used by a subsequent comparison or
ratio coin. Freeze the first policy before collecting the menus needed by
its continuations. Induction on the finite tree preserves its exact law,
including table-dependent signal probabilities. No finiteness assumption
on the set of all possible codes is required.
-/

@[expose] public section
namespace SFM.MeasuredSample

open Finset Kernels PolicyTrace FiniteMenu.Simulation
open scoped Classical
noncomputable section

variable {α β γ : Type} [Fintype α] {h : History α}

theorem Public.observe (F : Forms α) (h : History α) :
    Public h (fun f => FiniteMenu.observe F f h) := by
  refine ⟨F, fun G hG l hl f g he => ?_⟩
  funext i
  dsimp only
  obtain ⟨a, hi⟩ := i
  by_cases ha : a.Supported h
  · have hs := FiniteMenu.support_mono ha (fun _ hq => hl hq)
    have hfg := FiniteMenu.sign_congr (hG hi) hs he
    rw [FiniteMenu.observe_form hi ha, FiniteMenu.observe_form hi ha]
    simp only [hfg.1, hfg.2]
  · simp only [FiniteMenu.observe, Menu.restrictSigns, FiniteMenu.menu, ha, ↓reduceIte]

theorem Measured.form {a : Form (Finset α)} (ha : a.Supported h) :
    Measured h (fun f => a.eval f) :=
  ⟨_, Public.const h a, fun _ => ⟨ha, rfl⟩⟩

namespace Compiles

variable [DecidableEq α] {D : Decoder α β} {E : Decoder α γ}
    {v : Goal α β} {q d b : ℕ} {F : Forms α}

theorem signal {r : Ratio (Finset α)} (hr : r.Supported h)
    {w : Bool → Goal α β} (hw : ∀ u, Compiles h q D (w u)) :
    Compiles h q D (fun f g => mix (r.prob f) (fun u => w u f g)) := by
  obtain ⟨A, b, ha⟩ := family hw
  refine ⟨insert r.num (insert r.den A), b+1, fun G hG l hl => ?_⟩
  obtain ⟨hn, he⟩ := insert_subset_iff.mp hG
  obtain ⟨hd, hA⟩ := insert_subset_iff.mp he
  choose p hp hp' using fun u => ha u G hA l hl
  let a := FiniteMenu.coin hn hd (FiniteMenu.support_mono hr.1 (fun _ hx => hl hx))
    (FiniteMenu.support_mono hr.2 (fun _ hx => hl hx))
  refine ⟨fun z => .signal a (fun u => p u z), fun z => ?_, fun f hf g => ?_⟩
  · rw [Safe]
    exact fun u => hp u z
  · rw [payoff]
    exact congrArg (mix (r.prob f)) (funext (fun u => hp' u f hf g))

theorem tree (p : Tree (FiniteMenu.menu F) D.Code h q b) (hs : Safe D.paid p)
    {k : β → Goal α γ}
    (hk : ∀ l, h ⊆ l → ∀ c, D.paid l c →
      Compiles l d E (fun f g => k (D.eval f c) f g)) :
    Compiles h (q+d) E (fun f g => payoff (FiniteMenu.menu F) f
      (fun c => k (D.eval f c) f g) p) := by
  induction p with
  | output y =>
    rw [Safe] at hs
    exact (hk _ (List.Subset.refl _) y hs).mono (Nat.le_add_left _ _)
  | @query h q b a next ih =>
    rw [Safe] at hs
    rw [Nat.succ_add]
    apply ask
    apply select (Public.observe F (a :: h)) (v := fun z f g =>
      payoff (FiniteMenu.menu F) f (fun c => k (D.eval f c) f g) (next z))
    exact fun z => ih z (hs z) (fun l hl => hk l (fun {_} hx => hl (List.mem_cons_of_mem _ hx)))
  | signal a next ih =>
    rw [Safe] at hs
    exact signal a.property (w := fun z f g =>
      payoff (FiniteMenu.menu F) f (fun c => k (D.eval f c) f g) (next z))
      (fun z => ih z (hs z) hk)

/-- The continuation is constructed using the paid *code* of the output.
Only the law on the right uses its real value. -/
theorem post (hv : Compiles h q D v) {k : β → Goal α γ}
    (hk : ∀ l, h ⊆ l → ∀ c, D.paid l c →
      Compiles l d E (fun f g => k (D.eval f c) f g)) :
    Compiles h (q+d) E (fun f g => v f (fun y => k y f g)) := by
  obtain ⟨F, b, ha⟩ := hv
  obtain ⟨p, hs, hp⟩ := ha F (Subset.refl _) h (List.Subset.refl _)
  exact (select (Public.observe F h) (v := fun z f g =>
      payoff (FiniteMenu.menu F) f (fun c => k (D.eval f c) f g) (p z))
      (fun z => tree (p z) (hs z) (k := k) hk)).congr
    (fun f hf g => hp f hf (fun y => k y f g))

theorem continue_fixed {v : Goal α β} (hv : Compiles h q (discrete α β) v)
    {k : β → Goal α γ} (hk : ∀ l, h ⊆ l → ∀ y, Compiles l d E (k y)) :
    Compiles h (q+d) E (fun f g => v f (fun y => k y f g)) :=
  hv.post (k := k) (fun l hl y _ => hk l hl y)

theorem map {v : Goal α β} (hv : Compiles h q (discrete α β) v) (k : β → γ) :
    Compiles h q (discrete α γ) (fun f g => v f (fun y => g (k y))) :=
  hv.post (d := 0) (k := fun y _ g => g (k y)) (fun l _ c _ => fixed l 0 (k c))

end Compiles
end
end SFM.MeasuredSample
