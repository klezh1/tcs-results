module

public import SFM.FiniteMenuTrialControl
public import SFM.FiniteMenuGlobal

/-!
# A complete sign controller for primary trials

Fix the menu, projection and paid corners once. The returned controller
tests the mass, specifies the law on a fixed alphabet, reads all pilot
requests and determines the winner after any compatible continuation.
The zero-mass branch imposes no new measurement conditions.
-/

@[expose] public section
namespace SFM.FiniteMenu.Global
open Finset Kernels SlabSlack BaseField Widths Folds Trial Catalogue
open scoped Classical
noncomputable section

variable {N n m r K d : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    {R : Finset ℝ} {a δ : ℝ} {h : List (Addr N)}
    (P : Global N) (q φ : α → ℝ) (proj : Finset α → Addr N)

theorem primary_setup (ha : a ∈ R) (hb : tick a δ n ∈ R)
    (hab : a < tick a δ n) (hm' : 0 < m) (hn : n ≤ P.bound) (hd : d ≤ P.bound)
    (paid : Repair.primary q φ proj ⊆ h.toFinset) :
    Setup (joint (thresholdLaw ha hb hab) (shifts hm'))
      (Repair.meshTotal q φ proj a δ n) (fun z => doubled q φ proj n z.1)
      P.target P.aggregate P.numbers d h := by
  have stock : primaryInputs (Addr N) P.bound ⊆ P.aggregate :=
    (P.profiles le_rfl le_rfl).trans (P.measured_sums.trans P.sums_in)
  exact ⟨P.trials (Subset.refl _) (Subset.refl _) hd,
    stock (integral_mem q φ proj hn a δ), fun z _ => stock (doubled_mem q φ proj hn z.1),
    Repair.meshTotal_paid q φ proj a δ n paid,
    fun z _ => Repair.primary_supported q φ proj paid z.1 (2*n)⟩

theorem primary_control (hm : Mesh R a δ n) (ha : a ∈ R) (hb : tick a δ n ∈ R)
    (hab : a < tick a δ n) (hm' : 0 < m) (hn : n ≤ P.bound)
    (hd : d ≤ P.bound) (hcut : 2 * n ≤ 2 ^ d)
    (paid : Repair.primary q φ proj ⊆ h.toFinset) (hk : (n*m)^r ≤ K) :
    ∃ launch : Menu.Signs P.I → Bool × PublicDraw (Fin r → ℝ × Fin m) K,
      ∀ (w : Addr N → ℝ) (off : ℝ) (hf : IsSubmodular (fun A => w (proj A) - off)),
        let b := sweep R a (tick a δ n) (profile (fun A => w (proj A) - off) q φ)
        let out := launch (observe P.target w h)
        (out.1 = true ↔ 0 < b) ∧
        ∀ hp : 0 < b, (P.primary_setup q φ proj ha hb hab hm' hn hd paid).Ready
          out.2 (BaseField.primary hf q φ ha hb hab hm' hp) w := by
  obtain ⟨launch,hl⟩ := primary_lottery q φ proj hm ha hb hab hm' hn hcut
    (P.primary le_rfl hd) paid hk
  refine ⟨launch, fun w off hf => ⟨(hl w off hf).1, fun hp => ?_⟩⟩
  exact Setup.ready _ hm.pos (measured_primary q φ proj hm ha hb hab hm' w off hf hp)
    (primary_covers hf q φ ha hb hab hm' hp (Repair.mesh_covers hm hcut)) ((hl w off hf).2 hp)

end
end SFM.FiniteMenu.Global
