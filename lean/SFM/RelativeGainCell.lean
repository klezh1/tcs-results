module
public import SFM.RelativeGainPlan
public import SFM.RelativeGainRows
public import SFM.RelativeGainPrior

/-!
# Cell observations in a menu of plans

The proof uses only present prefix weights and the ordinary word law of
each plan. The plan for a tape pair is identified by its menu index.
The launch condition, including the decrease and all stored row words,
is then proved for the mixture over both independently chosen tapes.
-/

@[expose] public section
namespace SFM.LiveProgress.Frame.Windows.Recording
open Finset Slab PressureAssembly RelativeGain Movement InternalPrice.Rates Resample
open InformationCost Prior
open scoped Classical
noncomputable section

variable {α ι σ β I W E : Type*} {γ δ Ω Y : Type}
  [Fintype α] [Fintype ι] [Fintype σ] [DecidableEq α] [DecidableEq ι]
  [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β} {t : Slab.Scale ι}
  {A : Frame D r t Ω} {B : A.Windows W} {h : A.Positive}
  [Fintype W] [DecidableEq W] {J : I → Type*} {S : ∀ i, A.Setting (J i)}
  {L : Side α ι W γ} {R : Side α ι W δ}
  {N : ℕ} {g : ℝ} [Fintype Y]
  [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
  (P : B.Recording h S L R Y N g)
  {M : Type} [Fintype Ω] [Fintype M]
  {s : Budget.Scale} {n horizon time : ℕ}
  {μ : Law Ω} {G : Ω → Prop} {X : M → Ω → Bool} {label : α → M}
  {weight : ℕ → Ω → ℝ} {erase : ℕ → Ω → Prop}
  (C : Rows.Check s n horizon time μ X weight erase G label)
  (hν : A.ν = PriceTransport.Channel.restrict μ G
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) C.half))
  (hX : ∀ i o, o ∈ A.ν.support →
    Posterior.bit (A.V o).X i = flag (fun x => X (label i) x = true) o)

omit [Fintype W] [DecidableEq W] [Fintype M] in
include hν hX in
theorem row_bits :
    SameBits (μ := μ) (G := G) (row := Rows.lookup A.ν) (F := B.tables h)
      (fun i => X (label i)) := by
  apply Rows.observed A.ν hν
  intro i o ho
  change Posterior.bit (A.V (Rows.lookup A.ν o).val).X i = _
  rw [Rows.lookup_val A.ν ho]
  exact hX i o ho

variable {Table Code Q Addr Reply Out Draw Data Local : Type}
  {Signs : List Q → Type} [Fintype Reply] [Fintype Draw]
  (K : Kernels.Problem Table Code Q Addr Reply Out Signs)
  (x : Ω → Table)
  (plans : E → InformationCost.Plan Ω Q Reply Out Draw Data Local Signs)
  (cost : E → ℕ) (paid : List Q)

include C hν hX in
theorem launch_plans (index : L.Draw × R.Draw → E)
    (report : ∀ z, Word Reply Draw (plans (index z)).length → Y)
    (hq : ∀ z, (cost (index z) : ℝ) ≤ allowance s)
    (hs : ∀ z (o : ↥A.ν.support), 0 < μ.p o.val → ∀ f : Y → ℝ,
      avg ((plans (index z)).wordLaw K x paid o) (fun d => f (report z d)) =
      ∑ y, P.chance z.1 z.2 o y * f y) :
    P.Launch s (InformationCost.Plan.tests K x plans cost paid μ X
      (rowRecords X weight erase s n horizon time) (s.p (-960000)) s.n) := by
  let law := fun z i => imageLaw ((plans (index z)).wordLaw K x paid i) (report z)
  have hr := Rows.on_row A.ν hν P.law (fun _ => rfl)
  refine P.launch_reports law (fun _ => id) hr ?_ (row_bits C hν hX) C.limit C.conditional ?_
  · intro z i hi hg f
    have ho := Rows.support A.ν hν hg
    have hrow : Rows.lookup A.ν i = ⟨i, ho⟩ := Rows.lookup_eq A.ν ⟨i,ho⟩
    rw [hrow]
    exact (image_projects _ _ f).symm.trans (hs z ⟨i,ho⟩ hi f)
  · intro z
    exact InformationCost.Plan.report_tested K x paid μ X _ plans cost (index z)
      (report z) (s.positive _) (zero_lt_one.trans_le s.one_le) (hq z)

end
end SFM.LiveProgress.Frame.Windows.Recording
