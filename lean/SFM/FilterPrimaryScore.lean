module
public import SFM.FilterPrimaryOffer
public import SFM.EpochCountsScores
public import SFM.BaseFieldPrimaryPrice

/-!
# The paid primary score on the actual oracle

Only the accepted slots need to be measured. Their common comparison
vector is evaluated at every compatible row after subtracting exactly
the offset of the current restriction.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design.Launch
open Finset CenterUpdate RelativeGain BaseField BaseField.Windows FilterMesh FilterPilot
open Widths FiniteMenu FiniteMenu.Catalogue InformationCost
open scoped Classical
noncomputable section

variable {V Ω σ κ α β : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d A L K : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] {R : Design H k n d} {P : H.Active α}
  [LinearOrder β] {r : α ↪ β}
  {ν : SlabSlack.Law Ω} {f : Ω → Finset (Fin n) → ℝ}
  {l : List (Finset (Fin n))} {ρ : RestrictionAudit.Labels (Fin n) α}
  {M : Global n} {D : Site ν f M.target l ρ P.layout}
  {U : D.Measurements r (scale P k)} {w : Window V d}
  (T : R.Launch P U w L K) (x : Region (width w.1) w.2 P.layout.q)
  (hA : 0 < A) (i : Fin K)
  (Y : ∀ a, (R.primaryScene P w.1 x hA (T.word i a)).Design (block P.layout (width w.1) w.2))
  (τ : Instruction α P.Index → ℝ) {m : List (Addr n)}

structure Scores (m : List (Addr n)) where
  vector : Trial.Scores M.aggregate M.numbers L
  paid : ∀ a, T.accepted i a = true →
    (vector.M a).Supported m ∧ (vector.L a).Supported m
  eq : ∀ a, T.accepted i a = true → ∀ o ∈ ν.support,
    (vector.M a).eval (f o) + (vector.L a).eval (f o) / (vector.a a : ℝ) =
      (Y a).M (U.frame.V o).f (prior P.layout (width w.1) w.2) τ +
      (Y a).L (U.frame.V o).f τ / (A:ℝ)^2

theorem scores (ha : Listed M.numbers ((A:ℝ)^2))
    (hm : ∀ a, T.accepted i a = true →
      Nonempty ((Y a).Measured (prior P.layout (width w.1) w.2)
        (RestrictionAudit.expand ρ) M m τ)) :
    Nonempty (T.Scores x hA i Y τ m) := by
  let value := fun (a : Fin L) (g : Addr n → ℝ) (off : ℝ) =>
    (Y a).M (fun S => g (RestrictionAudit.expand ρ S)-off) (prior P.layout (width w.1) w.2) τ +
    (Y a).L (fun S => g (RestrictionAudit.expand ρ S)-off) τ / (A:ℝ)^2
  have hv : ∀ a, T.accepted i a = true → Trial.Formula M m ((A:ℝ)^2) (value a) :=
    fun a h => Trial.of_scene (hm a h) _
  obtain ⟨p,hp⟩ := Trial.bundle _ value ha hv
  refine ⟨⟨p,fun a h => ⟨(hp a h).1,(hp a h).2.1⟩,?_⟩⟩
  intro a h o ho
  rw [(hp a h).2.2 (f o) (f o (RestrictionAudit.expand ρ ∅)), U.table o ho]
  rw [show FiniteMenu.localTable (RestrictionAudit.expand ρ) (some (RestrictionAudit.expand ρ ∅))
        (f o) = (fun S => f o (RestrictionAudit.expand ρ S) - f o (RestrictionAudit.expand ρ ∅)) from
      funext (FiniteMenu.local_some _ _ _)]

variable {T x hA i Y τ} (S : T.Scores x hA i Y τ m)

def Scores.pick (π : Kernels.Menu.Signs M.I) : Option (Fin L) :=
  T.setup.pick (T.word i) m S.vector π

theorem Scores.charge (h : Large s n) (hv : Fintype.card V ≤ n+2)
    (hs : Fintype.card α ≤ n) (a : Fin L) (ha : T.accepted i a = true)
    (hb : (Y a).Built (R.primaryScene P w.1 x hA (T.word i a)).mainWitness
      (prior P.layout (width w.1) w.2))
    (o : Ω) (ho : o ∈ ν.support) (ht : (Y a).good (U.frame.V o).f τ) :
    (S.vector.M a).eval (f o) + (S.vector.L a).eval (f o) / (S.vector.a a : ℝ) ≤
      sparseRate n * R.primaryBill P w.1 x A (U.frame.V o).f (T.word i a) := by
  rw [S.eq a ha o ho]
  exact R.primary_price P w.1 x hA (T.word i a) h hv hs hb (U.frame.V o).submodular ht

end
end SFM.LiveProgress.Reset.Design.Launch
