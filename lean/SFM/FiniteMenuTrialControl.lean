module

public import SFM.FiniteMenuTrialSelection

/-!
# A public draw, a pilot decision and a measured winner

The decisions in this module are fixed before the table is chosen.
Before the pilots, each word and the sign vector specify which pilots
to run and their activation exponents. Afterwards the same word, the
reported affine scores and the new signs determine the winner. Rejected
positions can hold arbitrary unmeasured dummy forms.
-/

@[expose] public section
namespace SFM.FiniteMenu.Trial
open Finset Kernels SlabSlack BaseField
open scoped Classical
noncomputable section

variable {Q : Type} [Fintype Q] {X : Type*} {μ : Law X} {b : Form Q} {Z : X → Form Q}
  {G F : Finset (Form Q)} {C : Finset ℚ} {d r K : ℕ} {h : List Q}

/-- Inputs to the pilots use only the original paid history. -/
structure Setup (μ : Law X) (b : Form Q) (Z : X → Form Q) (G F : Finset (Form Q))
    (C : Finset ℚ) (d : ℕ) (h : List Q) : Prop where
  menu : menuForms F C d ⊆ G
  mass : b ∈ F
  twice : ∀ t ∈ μ.support, Z t ∈ F
  paid : b.Supported h
  supported : ∀ t ∈ μ.support, (Z t).Supported h

/-- The data type of a pilot report is independent of the table. -/
structure Scores (F : Finset (Form Q)) (C : Finset ℚ) (r : ℕ) where
  M : Fin r → Form Q
  L : Fin r → Form Q
  a : Fin r → ℚ
  memM : ∀ i, M i ∈ F
  memL : ∀ i, L i ∈ F
  memA : ∀ i, a i ∈ C

namespace Setup
variable (s : Setup μ b Z G F C d h)

def inspect (t : X) : Menu.Signs ↥G → Bool × Fin (d+1) :=
  if ht : t ∈ μ.support then
    (read_activation s.menu s.mass (s.twice t ht) s.paid (s.supported t ht)).choose
  else fun _ => (false, 0)

def pick (t : Fin r → X) (l : List Q) (p : Scores F C r) :
    Menu.Signs ↥G → Option (Fin r) :=
  if hv : h ⊆ l ∧ ∀ i, t i ∈ μ.support then
    (read_calibrated s.menu s.mass s.twice (support_mono s.paid (fun _ ha => hv.1 ha))
      (fun u hu => support_mono (s.supported u hu) (fun _ ha => hv.1 ha))
      hv.2 p.memM p.memL p.memA).choose
  else fun _ => none

variable {δ : ℝ} {x : Q → ℝ} {P : Profile X} {D : PublicDraw (Fin r → X) K}

theorem inspect_eq (hδ : 0 < δ) (hp : Represents μ b Z x (rescale P hδ))
    {t : X} (ht : t ∈ μ.support) :
    let a := s.inspect t (observe G x h)
    (a.1 = true ↔ P.accept t) ∧ (dyadic a.2.val : ℝ) = P.p d t := by
  rw [inspect, dite_eq_left ht]
  obtain ⟨hv,he⟩ := (read_activation s.menu s.mass (s.twice t ht) s.paid
    (s.supported t ht)).choose_spec x
  refine ⟨hv.trans (acceptance_eq hδ hp ht), he.trans ?_⟩
  rw [hp.mass, hp.twice _ ht]
  exact rescale_activation P hδ d t

theorem pick_eq (hδ : 0 < δ) (hp : Represents μ b Z x (rescale P hδ))
    {t : Fin r → X} (ht : ∀ i, t i ∈ μ.support) {l : List Q} (hl : h ⊆ l)
    (p : Scores F C r)
    (paid : ∀ i, (s.inspect (t i) (observe G x h)).1 = true →
      (p.M i).Supported l ∧ (p.L i).Supported l) :
    s.pick t l p (observe G x l) =
      BaseField.select (fun i => P.accept (t i)) (calibrated P t d p.M p.L p.a x) := by
  rw [pick, dite_eq_left (And.intro hl ht)]
  exact (read_calibrated s.menu s.mass s.twice (support_mono s.paid (fun _ ha => hl ha))
    (fun u hu => support_mono (s.supported u hu) (fun _ ha => hl ha)) ht
      p.memM p.memL p.memA).choose_spec x P δ hδ hp
    (fun i hi => paid i ((s.inspect_eq hδ hp (ht i)).1.mpr hi))

structure Ready (D : PublicDraw (Fin r → X) K) (P : Profile X) (x : Q → ℝ) : Prop where
  covered : P.Covers d
  law : D.abstractLaw = trials (P.publicDraw covered) r
  informed : ∀ i j,
    let t := D.codes.decode i j
    let a := s.inspect t (observe G x h)
    (a.1 = true ↔ P.accept t) ∧ (dyadic a.2.val : ℝ) = P.p d t
  selection : ∀ i l, h ⊆ l → ∀ p : Scores F C r,
    let t := D.codes.decode i
    (∀ j, (s.inspect (t j) (observe G x h)).1 = true →
      (p.M j).Supported l ∧ (p.L j).Supported l) →
    s.pick t l p (observe G x l) =
      BaseField.select (fun j => P.accept (t j)) (calibrated P t d p.M p.L p.a x)

theorem ready (hδ : 0 < δ) (hp : Represents μ b Z x (rescale P hδ)) (hd : P.Covers d)
    (hD : D.abstractLaw = trials (P.publicDraw hd) r) : s.Ready D P x := by
  have hs (i : Fin K) (j : Fin r) : D.codes.decode i j ∈ μ.support := by
    have hw := D.codes.decode_mem i
    rw [congrArg SlabSlack.Law.support hD] at hw
    rw [← hp.law]
    exact Fintype.mem_piFinset.mp hw j
  exact ⟨hd, hD, fun i j => s.inspect_eq hδ hp (hs i j),
    fun i _ hl p => s.pick_eq hδ hp (hs i) hl p⟩

namespace Ready
variable {s} (a : s.Ready D P x) {V : X → ℝ} {B c : ℝ}

include a in
theorem quality (hB : 0 < B) (hv : ∀ t ∈ P.μ.support, 0 ≤ V t) (havg : P.μ.mean V ≤ B) :
    Quality D P d V B := quality_of_law D a.covered a.law hB hv havg

include a in
theorem choose (hq : Quality D P d V B) (i : Fin K)
    (hf : P.failed d V B (D.codes.decode i) = 0) (hc : 0 ≤ c)
    {l : List Q} (hl : h ⊆ l) (p : Scores F C r)
    (paid : ∀ j, (s.inspect (D.codes.decode i j) (observe G x h)).1 = true →
      (p.M j).Supported l ∧ (p.L j).Supported l)
    (cal : ∀ j, (s.inspect (D.codes.decode i j) (observe G x h)).1 = true →
      (p.M j).eval x + (p.L j).eval x / (p.a j : ℝ) ≤ c * V (D.codes.decode i j)) :
    let t := D.codes.decode i
    ∃ j, s.pick t l p (observe G x l) = some j ∧ P.accept (t j) ∧
      calibrated P t d p.M p.L p.a x j ≤ c * (2 * B) ∧
      P.b / 2 ≤ 2 * P.h * P.p d (t j) * P.H (t j) ∧
      2 * P.h * P.p d (t j) * P.H (t j) ≤ P.b :=
  hq.measured a.covered i hf hc (fun j hj => cal j ((a.informed i j).1.mpr hj))
    (a.selection i l hl p paid)

end Ready
end Setup
end
end SFM.FiniteMenu.Trial
