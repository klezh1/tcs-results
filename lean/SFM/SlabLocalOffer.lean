module

public import SFM.SlabLocalObservation
public import SFM.RelativeGainTested

/-!
# Offering the within-slab measurement as an ordinary experiment

The retained visits determine which estimator to analyze. The gain paid
by the controller is computed on the whole ordinary law, with all parts
of the transcript kept. At zero total width the same allowance can be
used for an immediate return.
-/

@[expose] public section
namespace SFM.SlabLocal
open Finset Slab Resample RelativeGain Movement MeasuredSample
open FiniteMenu InformationCost LiveProgress
open scoped Classical
noncomputable section

variable {α ι σ β Ω : Type} [Fintype α] [Fintype ι] [Fintype σ]
  [DecidableEq α] [DecidableEq ι] [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β}
  {s : Budget.Scale} {t : Slab.Scale ι} {A : Frame D r t Ω}

structure Ready (s : Budget.Scale) (A : Frame D r t Ω) : Prop where
  large : 1024 ≤ s.p 1
  width : t.w ≤ 2 * s.p (-31999680)
  labels : ∀ z, ((D.region z).card : ℝ) ≤ 2 * s.p 32000
  calibrated : ∀ o ∈ A.ν.support, ∀ z, Calibrated (A.V o) z
  precise : ∀ o ∈ A.ν.support, ∀ p ∈ A.ν.support,
    |total (A.V o) / A.θ o - total (A.V p) / A.θ p| ≤ s.p (-6400000000)

namespace Ready
variable (B : Ready s A)
  {E : Type*} {T : Tests E}

include B in
theorem zero (h : ¬ ∀ o ∈ A.ν.support, 0 < total (A.V o))
    (e : E) (hc : T.allowance e ≤ allowance s) : A.SlabTest s T := by
  exact ⟨allowance s, T.gain e, Tests.tested_single e (Nat.cast_le.mpr hc) le_rfl,
    B.large, B.width, B.labels, B.calibrated, B.precise, allowance_le s,
    fun hp => False.elim (h hp)⟩

variable [Fintype Ω] {M : Type} [Fintype M]
  {n horizon time : ℕ} {μ : Law Ω} {G : Ω → Prop} {X : M → Ω → Bool} {label : α → M}
  {wt : ℕ → Ω → ℝ} {erase : ℕ → Ω → Prop}
  (C : Rows.Check s n horizon time μ X wt erase G label)
  (hν : A.ν = PriceTransport.Channel.restrict μ G
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) C.half))
  (hX : ∀ i o, o ∈ A.ν.support →
    Posterior.bit (A.V o).X i = flag (fun x => X (label i) x = true) o)
  (hsep : Separation s D μ G (fun i => X (label i)))

include B C hν hX hsep in
theorem entered {K : Ω → Law (Choice D)} (H : Correct A.ν A.V K)
    (ht : T.tested (allowance s)
      (decrease (combine μ K) Prod.snd (bits Prod.fst X)
        (pull Prod.fst (rowRecords X wt erase s n horizon time)) (s.p (-960000)) s.n)) :
    A.SlabTest s T := by
  have hx (i : α) (o : Ω) (ho : o ∈ A.ν.support) : mark A.V i o = X (label i) o := by
    have h := hX i o ho
    by_cases he : i ∈ (A.V o).X <;> cases hv : X (label i) o <;>
      simp [Posterior.bit, flag, he, hv, mark] at h ⊢
  have hc (i j : α) : LocalCover μ (rowRecords X wt erase s n horizon time) G
      (X (label i)) (X (label j)) (s.p 704000) :=
    (C.conditional i j).mono (s.mono (by decide : (672000 : ℤ) ≤ 704000))
  refine ⟨_, _, ht, B.large, B.width, B.labels, B.calibrated, B.precise,
    allowance_le s, fun _ => ?_⟩
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, H.evidence hν hx hc hsep⟩

variable {Q : Type} [Fintype Q] {F : Finset (Kernels.Form Q)}
  {l : List Q} {legal : (Q → ℝ) → Prop} (x : Ω → {x // legal x})
  (φ : Finset α → Q) {Draw Data : Type} [Fintype Draw]

include B C hν hX hsep in
theorem physical (hn : Fintype.card α ≤ n) (hF : ForSlab.list Q n ⊆ F)
    (hr : ∀ o ∈ A.ν.support, Realizes φ (x o).val (A.V o))
    (W : σ → Kernels.Form Q) (hw : masses W ⊆ F) (hl : ∀ z, (W z).Supported l)
    (he : ∀ o ∈ A.ν.support, ∃ a : ℝ, 0 < a ∧ ∀ z, (W z).eval (x o).val = a*(A.V o).L z)
    (hw₀ : ∀ o, 0 ≤ wt time o) (y : Q) :
    let P := (menu F).exactProblem legal
    ∃ (Y : Type) (p : Tree (menu F) Y l (allowance s) (Fintype.card σ)),
      ∀ next : Physical.Continue Ω Q (Kernels.Menu.Signs ↥F) Draw Y Data (menu F).Label,
        A.SlabTest s (Plan.tests P x (fun _ : Unit => Physical.stage P x p (wt time) y next)
          (fun _ => allowance s) l μ X (rowRecords X wt erase s n horizon time)
          (s.p (-960000)) s.n) := by
  intro P
  by_cases hp : ∀ o ∈ A.ν.support, 0 < total (A.V o)
  · obtain ⟨p,hp'⟩ := launch_choice hn hF B.large B.labels x φ hr B.calibrated hp W hw hl he
    refine ⟨Choice D,p,fun next => B.entered C hν hX hsep hp' ?_⟩
    obtain ⟨o,ho⟩ := Rows.nonempty A.ν
    obtain ⟨d⟩ := Choice.nonempty (A.V o) (B.calibrated o ho) (hp o ho)
    have hpos : ∀ i, 0 < μ.p i → 0 < wt time i :=
      fun i hi => (hw₀ i).lt_of_ne fun e => hi.ne' (by rw [C.rows, ← e, zero_div])
    exact Physical.stage_tested P x p (wt time) y next hw₀ (fun _ _ => True) d
      PolicyTrace.Trace.answer μ (fun o => outputLaw (menu F) p (x o)) hpos
      (fun _ _ v => reportLaw_mean _ _ v) X _ _ _ () rfl
      (s.positive _) (zero_lt_one.trans_le s.one_le) le_rfl
  · exact ⟨Unit, .output (), fun _ => B.zero hp () le_rfl⟩

end Ready
end
end SFM.SlabLocal

namespace SFM.LiveProgress.Frame
open Slab
variable {α ι σ β Ω E E' : Type*} [Fintype α] [Fintype ι] [Fintype σ]
  [DecidableEq α] [DecidableEq ι] [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β}
  {s : Budget.Scale} {t : Slab.Scale ι} {A : Frame D r t Ω}

theorem SlabTest.extend {T : Tests E} {U : Tests E'} (a : A.SlabTest s T)
    (k : E → E') (hc : ∀ i, U.allowance (k i) ≤ T.allowance i)
    (hg : ∀ i, T.gain i ≤ U.gain (k i)) : A.SlabTest s U := by
  obtain ⟨q,g,ht,h⟩ := a
  exact ⟨q,g,Tests.tested_mono k hc hg ht,h⟩

end SFM.LiveProgress.Frame
