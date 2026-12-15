module

public import SFM.LiveProgressPrimary
public import SFM.LiveProgressMeasure

/-!
# Reading and offering a primary probe

The affine expression for one window is supported on its four initial
addresses. These same addresses provide the initial sampling rectangle
for every choice of the two tapes. The interior bisection comparisons
are charged to the selected test.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Primary.Field
open Finset Slab Widths BaseField Folds RelativeGain MeasuredSample RestrictionAudit
open scoped Classical
noncomputable section

variable {n : ℕ} {α ι σ β Ω W : Type} [Fintype α] [Fintype ι] [Fintype σ]
  [DecidableEq α] [DecidableEq ι] [LinearOrder β]
  {D : Layout α ι σ} {r : α ↪ β} {t : Slab.Scale ι}
  {ν : SlabSlack.Law Ω} {f : Ω → Finset (Fin n) → ℝ}
  {l : List (Finset (Fin n))} {ρ : RestrictionAudit.Labels (Fin n) α}
  (Z : Field ι W) (M : FiniteMenu.Global n) {H : Site ν f M.target l ρ D}
  (V : H.Measurements r t)

theorem dyadic (A : Frame D r t Ω) (hd : ∀ w, 2 ^ (Z.depth w) ≤ M.bound) (w : W) :
    ∃ a ∈ M.numbers, (Z.windows A).prob w = (a : ℝ) :=
  ⟨_, M.dyadic_mem (hd w), by simp [windows,FiniteMenu.Trial.dyadic]⟩

theorem paid_mass (hp : Z.MasksPaid D.q (Masks.project ρ D.A) l) (w : W) :
    Reply.Paid (ν := V.frame.ν) (f := f) (l := l) M.measured ((Z.windows V.frame).mass w) := by
  let A := upperSet (D.q + Z.angle w) (Z.threshold w)
  let B := upperSet (D.q - Z.angle w) (Z.threshold w)
  refine ⟨_, ?_, Repair.mixed_supported (Masks.project ρ D.A) (hp w) 1, ?_⟩
  · apply M.profiles le_rfl le_rfl
    exact FiniteMenu.mass_mem (Repair.profile_mem (Masks.project ρ D.A)
      (fun _ : Fin 1 => A) (fun _ => B) (fun _ => 1)
      (fun _ => by omega) (by rw [Fintype.card_fin]; omega)) 0
  intro o ho
  change _ = profile (Sparse.oracle V.frame o) D.q (Z.angle w) (Z.threshold w)
  rw [V.sparse_table M o ho,Repair.mixed_eval _ _ _ _ _ (f o (RestrictionAudit.expand ρ ∅)),
    Nat.cast_one,one_mul]
  rfl

end
end SFM.LiveProgress.Reset.Primary.Field

namespace SFM.Prior.Control
open Finset Slab LiveProgress PressureAssembly RelativeGain MeasuredSample RestrictionAudit
open scoped Classical
noncomputable section

variable {n T : ℕ} {s : Budget.Scale}
    {Ω β σ ι I W γ η : Type} [Fintype Ω] [Fintype σ] [Fintype ι]
    [Fintype γ] [Fintype η] [DecidableEq γ] [DecidableEq η] [Fintype W] [DecidableEq W]
    [DecidableEq ι] [LinearOrder β] {H : Ground n → Type}
    (M : FiniteMenu.Global n) (x : Ω → {f : SetAt n → ℝ // IsSubmodular f})
    (B : Type) [Fintype B] (u : Node T Ω H) (hu : u.positive)
    {g : Ground n} (E : Epoch g Ω) (ha : E.admitted (u.rows hu) s)
    {D : Layout (Fin E.restriction.size) ι σ} {r : Fin E.restriction.size ↪ β}
    {t : Slab.Scale ι}
    (C : Site.Reached (supported (u.rows hu) E.keep (E.retained_pos _ s ha))
      (fun a => (x a).val) M.target u.paid E.restriction D)
    (V : C.site.Measurements r t)
    (Z : Reset.Primary.Field ι W) {pos : V.frame.Positive}
    {J : I → Type} {S : ∀ i, V.frame.Setting (J i)}
    {L : Side (Fin E.restriction.size) ι W γ}
    {R : Side (Fin E.restriction.size) ι W η} {N : ℕ} {q : ℝ}
    (P : (Z.windows V.frame).ProbeLayout pos S L R N q)

theorem offer_primary (hn : s.n = n) (ht : ((source T Ω H).now u).time ≤ T)
    (hb : ∃ b, ∀ a, E.keep a ↔ ∀ j, b ≤ j → j ≤ ((source T Ω H).now u).time →
      ¬ ((source T Ω H).now u).fresh j a)
    (hs : E.Stable (fun a => designated (x a).val) (u.rows hu) s)
    (hp : ∀ U ∈ complete D E.restriction.labels, U ∈ u.paid)
    (hW : Fintype.card W ≤ M.bound) (hw : Fintype.card W ≤ n^44)
    (hd : ∀ w, 2 ^ (Z.depth w) ≤ M.bound)
    (left : ∀ z w, (L.atoms z w).toFinset = Z.left D.q w)
    (right : ∀ v w, (R.atoms v w).toFinset = Z.right D.q w)
    (paid : Z.MasksPaid D.q (Masks.project E.restriction.labels D.A) u.paid) :
    P.Launched s (testsAt M x B s u hu) :=
  offer_probe M x B u hu E ha C V P hn ht hb hs hp hW hw (Z.dyadic M V.frame hd)
    (fun z v w => (Z.receipt E.restriction.labels u.paid V.frame paid w
      (left z w) (right v w)).supported)

end
end SFM.Prior.Control
