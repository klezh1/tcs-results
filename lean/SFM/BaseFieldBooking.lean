module

public import SFM.BaseFieldDeckCuts
public import SFM.InternalPricePaddedEntry
public import SFM.InternalPricePaddedLoss

/-!
# Booking all the cuts of one family

An installed comparison has one phase, keyed by its canonical anchor.
Only its endpoint orders can change after installation. Every allowed
cut yields a ledger on the physical ground set with the same readings.
The score drop and the exchange budget thus refer to the same activation
law and the same arrangement of the intervening unchanged pieces.
-/

@[expose] public section
namespace SFM.BaseField
open Finset Slab SlabSlack LiveProgress PressureAssembly Interleave
noncomputable section

variable {α ι W σ β Ω : Type} [Fintype α] [Fintype ι] [Fintype σ]
    [DecidableEq α] [DecidableEq ι] [LinearOrder β]
    {D : Layout α ι σ} {r : α ↪ β} {t : Scale ι}
    {V : Frame D r t Ω} {s : Budget.Scale}
    {B Z : W → Type} [∀ w, Fintype (B w)] [∀ w, DecidableEq (B w)]
    [∀ w, Fintype (Z w)] {R : ∀ w, Scene α ι (B w) (Z w)}
    {l : W → List ι} {T : ∀ w, (R w).Design (l w)}
    {P : W → Finset α} {X : V.Windows W}

structure Booking (T : ∀ w, (R w).Design (l w)) (X : V.Windows W)
    (P : W → Finset α) (s : Budget.Scale) where
  atom : ∀ w, (R w).atom = D.A
  score : ∀ w, ∀ i ∈ l w, (R w).q ((R w).label i) = D.q i
  predecessor : ∀ w, P w ∪ cover D.A ((R w).band (l w) 3) = X.pre w
  probability : ∀ w, X.prob w ≤ 1
  phase : Instruction α ι → ℝ
  support : ∀ w, (T w).supports phase
  executable : ∀ w, (T w).Executable (P w)
  K : ℕ
  passes : ∀ w, (R w).K ≤ K
  d : ℝ
  floor : s.p (-32000321) ≤ d
  distance : ∀ w, d ≤ (R w).d

namespace Booking
variable (S : Booking T X P s) {v : W → List ι} (hv : ∀ w, (T w).Allowed (v w))

def steps (w : W) := (S.executable w _ (hv w)).choose

theorem anchor (w : W) : (S.steps hv w).map Instruction.anchor = (T w).acts :=
  (S.executable w _ (hv w)).choose_spec.2.2.1

theorem ready (w : W) : (R w).Ready (S.steps hv w) :=
  (S.executable w _ (hv w)).choose_spec.2.1

def book : Padding.Booked D.A l P s where
  p := X.prob
  valid w := ⟨X.nn w, S.probability w⟩
  newOrder w := Scene.Design.output (R w) (l w) (v w)
  acts := S.steps hv
  ledger w := by
    rw [← S.atom w]
    exact (S.executable w _ (hv w)).choose_spec.1
  phase _ := stored S.phase
  support w I hI := by
    apply (Instruction.anchor_phase I (S.phase I.anchor)).mp
    apply S.support w
    rw [← S.anchor hv w]
    exact List.mem_map_of_mem hI
  metric w := (R w).cost
  K := S.K
  d := S.d
  floor := S.floor
  usable w := by
    rw [← S.atom w]
    intro I hI
    obtain ⟨⟨hn,hd,he⟩,hk⟩ := (S.ready hv w).1 I hI
    exact ⟨⟨hn,hd,fun z hz => ⟨(he z hz).1,
      fun i hi => (S.distance w).trans ((he z hz).2 i hi)⟩⟩,hk.trans (S.passes w)⟩

def M (f : Finset α → ℝ) (w : W) := (T w).M f (P w) S.phase

def L (f : Finset α → ℝ) (w : W) := (T w).L f S.phase

theorem measured (f : Finset α → ℝ) (w : W) :
    measuredBill D.A f ((S.book hv).phase w) ((S.book hv).acts w) = S.L f w := by
  change measuredBill D.A f (stored S.phase) (S.steps hv w) = (T w).L f S.phase
  rw [← measuredBill_anchor,S.anchor,← S.atom w]
  rfl

include S in
theorem scan_eq (f : Finset α → ℝ) (w : W) {u : List ι} (h : (l w).Perm u) :
    scan D.A (Interleave.price D.A f D.q) (P w) u = (R w).score f (P w) u := by
  rw [Scene.score,Slots.priceScan,S.atom w]
  apply scan_congr
  intro Q i hi
  rw [Interleave.price,Interleave.price,Function.comp_apply,S.score w i (h.mem_iff.mpr hi)]

variable [Fintype W] [DecidableEq W]
    (U : Padding D.A l P D.order)

def execution := U.execute V (S.book hv)

theorem path_bound (o : Ω) (w : W) :
    (S.execution hv U).plan.pathLoss o ((S.execution hv U).plan.path o w) ≤
      S.M (V.V o).f w := by
  rw [execution,U.path_loss,S.scan_eq _ w (.refl _),S.scan_eq _ w ((S.book hv).ledger w).perm]
  exact (S.executable w _ (hv w)).choose_spec.2.2.2 _ (V.V o).submodular _ (S.support w)

end Booking
end
end SFM.BaseField
