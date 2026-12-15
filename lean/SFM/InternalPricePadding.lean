module

public import SFM.InternalPricePilotExecution

/-!
# Retaining all unaffected pieces of the reference order

A gap preceding or following a selected window can be attached to that
window. Its atom list is the same before and after the change, so the
original ledger and installation bill remain valid without introducing
any extra random activation or comparison.
-/

@[expose] public section
namespace SFM.BaseField
open Finset Slab Interleave InternalPrice LiveProgress
open scoped Classical
noncomputable section

variable {α ι W : Type} [DecidableEq α]
  {A : ι → Finset α} {E : W → List ι} {P : W → Finset α} {order : List ι}

def padded (a b c : W → List ι) (w : W) := a w ++ b w ++ c w

structure Padding (A : ι → Finset α) (E : W → List ι) (P : W → Finset α) (order : List ι)
    [Fintype W] [DecidableEq W] where
  ls : List W
  nodup : ls.Nodup
  full : ls.toFinset = univ
  pre : W → List ι
  post : W → List ι
  total : ls.flatMap (padded pre E post) = order
  at_start : ∀ w, P w = Pieces.start A (padded pre E post) ls w ∪ cover A (pre w)

namespace Padding

structure Booked (A : ι → Finset α) (E : W → List ι) (P : W → Finset α)
    (s : Budget.Scale) where
  p : W → ℝ
  valid : ∀ w, 0 ≤ p w ∧ p w ≤ 1
  newOrder : W → List ι
  acts : W → List (Instruction α ι)
  ledger : ∀ w, Ledger A (P w) (E w) (newOrder w) (acts w)
  phase : W → Instruction α ι → ℝ
  support : ∀ w, ∀ I ∈ acts w, I.phase (phase w I)
  metric : W → ι → ι → ℝ
  K : ℕ
  d : ℝ
  floor : s.p (-32000321) ≤ d
  usable : ∀ w, Usable A (metric w) d K (acts w)

variable [Fintype W] [DecidableEq W] (U : Padding A E P order)

theorem extend {w : W} {v : List ι} {a : List (Instruction α ι)}
    (h : Ledger A (P w) (E w) v a) :
    Ledger A (Pieces.start A (padded U.pre E U.post) U.ls w)
      (padded U.pre E U.post w) (U.pre w ++ v ++ U.post w) a := by
  rw [U.at_start w] at h
  exact h.extend _ _

variable {σ β Ω : Type} [Fintype α] [Fintype ι] [Fintype σ]
  [DecidableEq ι] [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β} {t : Scale ι}
  {s : Budget.Scale} (R : Padding D.A E P D.order) (V : Frame D r t Ω)
  (H : Booked D.A E P s)

def execute : Execution V s W where
  order := R.ls
  nodup := R.nodup
  full := R.full
  p := H.p
  valid := H.valid
  old := fun _ => padded R.pre E R.post
  newOrder := fun _ => padded R.pre H.newOrder R.post
  acts := fun _ => H.acts
  origin := fun _ => R.total
  ledger := fun _ w => R.extend (H.ledger w)
  phase := fun _ => H.phase
  support := fun _ => H.support
  metric := fun _ => H.metric
  K := H.K
  d := fun _ => H.d
  floor := fun _ => H.floor
  usable := fun _ => H.usable

theorem shared (z o : Ω) : (R.execute V H).Shared z o :=
  ⟨fun _ => rfl,fun _ _ _ => rfl,rfl⟩

end Padding
end
end SFM.BaseField
