module
public import SFM.RelativeGainMenu

/-!
# Launching a cell test from the ordinary experiments

At each proposed tape pair the execution on the ordinary input need only
give the indicated law on the retained states. The full transcript may
be finer than the report used to decode the selected cell.
-/

@[expose] public section
namespace SFM.LiveProgress.Frame.Windows.Recording
open Finset Slab PressureAssembly RelativeGain Movement InternalPrice.Rates Resample
open scoped Classical
noncomputable section

variable {α ι σ β Ω I W Y E D' : Type*} {γ δ : Type}
  [Fintype α] [Fintype ι] [Fintype σ] [DecidableEq α] [DecidableEq ι]
  [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β} {t : Slab.Scale ι}
  {A : Frame D r t Ω} {B : A.Windows W} {h : A.Positive}
  [Fintype W] [DecidableEq W] {J : I → Type*} {S : ∀ i, A.Setting (J i)}
  {L : Side α ι W γ} {R : Side α ι W δ}
  {N : ℕ} {g : ℝ} [Fintype Y]
  [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
  (P : B.Recording h S L R Y N g)
  {U H M V : Type} {Z : H → Type} [Fintype U] [Fintype H] [Fintype M] [Fintype V]
  [∀ l, Fintype (Z l)] {s : Budget.Scale} {T : Tests E}
  {μ : Law U} {G : U → Prop} {row : U → ↥A.ν.support} {X : M → U → Bool}
  {label : α → M} {words : Records U H Z}

/-- Elementwise bounds on the fixed tapes suffice. In particular a single
menu experiment per tape pair is enough, by Tests.tested_single. -/
theorem launch_tapes
    (q : L.Draw × R.Draw → Law V) (π : V → U)
    (p : ∀ i, Projects μ (q i) π)
    (view : L.Draw × R.Draw → V → Y) (full : L.Draw × R.Draw → V → D')
    (hv : ∀ i x y, full i x = full i y → view i x = view i y)
    (hjoint : InSetting G row P.law π q view)
    (hbits : SameBits (μ := μ) (G := G) (row := row) (F := B.tables h) (fun i => X (label i)))
    (hloss : 1 - Movement.prob μ.p G ≤ ε s)
    (hcover : ∀ i j, LocalCover μ words G (X (label i)) (X (label j)) (κ s))
    (htest : ∀ i, T.tested (allowance s)
      (decrease (q i) (full i) (bits π X) (pull π words) (s.p (-960000)) s.n)) :
    P.Launch s T := by
  let w := RelativeGain.uniform (L.Draw × R.Draw)
  let ρ := fun a : (L.Draw × R.Draw) × V => π a.2
  have hp : Projects μ (combine w q) ρ := combine_projects μ w q π p
  refine .observe (combine w q) (fun x => view x.1 x.2)
    (fun x => G (ρ x)) (fun x => row (ρ x)) (bits ρ X) label (pull ρ words) _
    (s.positive (-960000)) (hjoint.realizes μ p) (hbits.project hp)
    ?_ (fun i j => hp.cover (hcover i j)) ?_
  · rw [hp.probability]
    exact hloss
  · exact tested_mixture T w μ q π p view full X words (s.positive _)
      (zero_lt_one.trans_le s.one_le) hv htest

theorem launch_reports {D₀ : Type} [Fintype D₀]
    (K : L.Draw × R.Draw → U → Law D₀)
    (report : L.Draw × R.Draw → D₀ → Y)
    (hprior : OnRow μ G row P.law)
    (hs : ∀ i x, 0 < μ.p x → G x → ∀ f : Y → ℝ,
      avg (K i x) (fun d => f (report i d)) = ∑ y, P.chance i.1 i.2 (row x) y * f y)
    (hbits : SameBits (μ := μ) (G := G) (row := row) (F := B.tables h) (fun i => X (label i)))
    (hloss : 1 - Movement.prob μ.p G ≤ ε s)
    (hcover : ∀ i j, LocalCover μ words G (X (label i)) (X (label j)) (κ s))
    (htest : ∀ i, T.tested (allowance s) (decrease (combine μ (K i)) Prod.snd
      (bits Prod.fst X) (pull Prod.fst words) (s.p (-960000)) s.n)) :
    P.Launch s T :=
  P.launch_tapes _ Prod.fst (fun i => combine_fst μ (K i)) _ (fun _ => Prod.snd)
    (fun i _ _ e => congrArg (report i) e) (hprior.reports K report hs)
    hbits hloss hcover htest

end
end SFM.LiveProgress.Frame.Windows.Recording
