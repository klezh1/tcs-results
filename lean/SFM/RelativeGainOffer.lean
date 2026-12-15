module
public import SFM.RelativeGainStage
public import SFM.RelativeGainCell

/-!
# Offering physically implemented plans as cell tests

Every tape pair gives a plan of the common public-word state type.
The offered plans can be included within an arbitrary larger menu. A
comparison with the gain of another test is unnecessary when the menu
includes each of these plans at its physical query cap.
-/

@[expose] public section
namespace SFM.LiveProgress
open Finset Resample RelativeGain InformationCost Movement
open scoped Classical
noncomputable section

namespace Tests

variable {E E' : Type*} {T : Tests E} {U : Tests E'}

/-- A lottery never exceeds the best payoff on its finite support. -/
theorem tested_iff {Q g : ℝ} :
    T.tested Q g ↔ ∃ e, (T.allowance e : ℝ) ≤ Q ∧ g ≤ T.gain e := by
  constructor
  · rintro ⟨ν, hQ, hg⟩
    obtain ⟨i, hi, hmax⟩ := exists_max_image ν.support T.gain (Rows.nonempty ν)
    refine ⟨i, hQ i hi, hg.trans ?_⟩
    rw [← ν.mean_const (T.gain i)]
    exact ν.mono hmax
  · rintro ⟨i, hQ, hg⟩
    exact tested_single i hQ hg

theorem tested_mono (k : E → E') (hc : ∀ i, U.allowance (k i) ≤ T.allowance i)
    (hg : ∀ i, T.gain i ≤ U.gain (k i)) {Q g : ℝ} (h : T.tested Q g) : U.tested Q g := by
  obtain ⟨i, hi, h'⟩ := tested_iff.mp h
  exact tested_single (k i) ((Nat.cast_le.mpr (hc i)).trans hi) (h'.trans (hg i))

end Tests

namespace Frame.Windows.Recording
open Slab PressureAssembly InternalPrice.Rates

variable {α ι σ β I W E E' : Type*} {γ δ Ω Y : Type}
  [Fintype α] [Fintype ι] [Fintype σ] [DecidableEq α] [DecidableEq ι]
  [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β} {t : Slab.Scale ι}
  {A : Frame D r t Ω} {B : A.Windows W} {h : A.Positive}
  [Fintype W] [DecidableEq W] {J : I → Type*} {S : ∀ i, A.Setting (J i)}
  {L : Side α ι W γ} {R : Side α ι W δ}
  {N : ℕ} {g : ℝ} [Fintype Y]
  [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
  (P : B.Recording h S L R Y N g)
  {s : Budget.Scale}

theorem Launch.extend {P : B.Recording h S L R Y N g} {T : Tests E} {U : Tests E'}
    (a : P.Launch s T) (k : E → E') (hc : ∀ i, U.allowance (k i) ≤ T.allowance i)
    (hg : ∀ i, T.gain i ≤ U.gain (k i)) : P.Launch s U := by
  cases a with
  | observe μ τ G row X labels words b hb joint bits loss cover tested =>
    exact .observe μ τ G row X labels words b hb joint bits loss cover
      (Tests.tested_mono k hc hg tested)

variable {M : Type} [Fintype Ω] [Fintype M]
  {n horizon time : ℕ}
  {μ : Law Ω} {G : Ω → Prop} {X : M → Ω → Bool} {label : α → M}
  {weight : ℕ → Ω → ℝ} {erase : ℕ → Ω → Prop}
  (C : Rows.Check s n horizon time μ X weight erase G label)
  (hν : A.ν = PriceTransport.Channel.restrict μ G
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) C.half))
  (hX : ∀ i o, o ∈ A.ν.support →
    Posterior.bit (A.V o).X i = flag (fun x => X (label i) x = true) o)
  {Table Code Q Addr Reply Out Draw Data : Type}
  {Signs : List Q → Type} [Fintype Reply] [Fintype Draw]
  (K : Kernels.Problem Table Code Q Addr Reply Out Signs)
  (x : Ω → Table) (paid : List Q) {q b : ℕ}
  (policy : L.Draw × R.Draw → Kernels.Policy Q Reply Y Signs paid q b)
  (y : Out) (next : L.Draw × R.Draw → Physical.Continue Ω Q Reply Draw Y Data Signs)

include C hν hX in
theorem launch_physical (dummy : Y)
    (hw : ∀ o, 0 ≤ weight time o) (hq : (q : ℝ) ≤ allowance s)
    (hp : ∀ z (o : ↥A.ν.support), 0 < μ.p o.val → ∀ f : Y → ℝ,
      (PolicyTrace.trial (MeasuredSample.withAnswer K (fun _ _ => True)) (x o)
        (policy z)).mean (fun r => f r.answer) =
      ∑ a, P.chance z.1 z.2 o a * f a) :
    P.Launch s (Plan.tests K x
      (fun z => Physical.stage K x (policy z) (weight time) y (next z))
      (fun _ => q) paid μ X (rowRecords X weight erase s n horizon time) (s.p (-960000)) s.n) := by
  refine P.launch_plans C hν hX K x _ _ paid id
    (fun z => Physical.report K x (policy z) (weight time) y dummy PolicyTrace.Trace.answer)
    (fun _ => hq) ?_
  intro z o ho f
  have hpos : 0 < weight time o := (hw o).lt_of_ne fun e => ho.ne' (by rw [C.rows, ← e, zero_div])
  exact (Physical.stage_payoff K x (policy z) (weight time) y (next z) hw
    (fun _ _ => True) hpos dummy PolicyTrace.Trace.answer f).trans (hp z o ho f)

end Frame.Windows.Recording
end
end SFM.LiveProgress
