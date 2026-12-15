module
public import SFM.FilterPrimaryPermit

/-!
# The winner as a statement on the original physical tables

The covered rows need not admit another measurement site on the old
layout. Their common physical sign word suffices to replay every
activation and the phase-specific score comparison in that layout.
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
  {pool : List (Instruction α P.Index)} {m : List (Addr n)}
  (Lk : InternalPrice.Install.Lookup P.layout.A (RestrictionAudit.expand ρ) pool m)
  {μ : SlabSlack.Law Ω}
open RestrictionAudit

def rawOffer {i : Fin K} {a : Fin L} (acc : T.accepted i a = true) :
    Offer P.layout.q (pull R.bank (plateau d) (lift P) w.1) w.1 w.2 ν.support
      (fun o => Competitor.table P.layout.A (table ρ (f o))) := by
  have he (o : Ω) (ho : o ∈ ν.support) : Competitor.table P.layout.A (table ρ (f o)) =
      Sparse.oracle U.frame o := by
    rw [Sparse.oracle,U.table o ho]
    exact congrArg (Competitor.table P.layout.A)
      (funext fun S => (FiniteMenu.local_some _ _ _ S).symm)
  exact {
    y := (T.offer acc).y
    on_grid := (T.offer acc).on_grid
    lower := (T.offer acc).lower
    upper := (T.offer acc).upper
    depth := (T.offer acc).depth
    cap := (T.offer acc).cap
    positive o ho := by rw [he o ho]; exact (T.offer acc).positive o ho
    accept o ho := by rw [he o ho]; exact (T.offer acc).accept o ho
    exact o ho := by rw [he o ho]; exact (T.offer acc).exact o ho
    cell := (T.offer acc).cell
  }

theorem raw (sub : μ.support ⊆ ν.support)
    (h : Large s n) (hv : Fintype.card V ≤ n+2) (hs : Fintype.card α ≤ n)
    (ha : Listed M.numbers ((A:ℝ)^2))
    (hb : ∀ a, (Y a).Built (R.primaryScene P w.1 x hA (T.word i a)).mainWitness
      (prior P.layout (width w.1) w.2))
    (hp : ∀ a, (Y a).acts ⊆ pool)
    (hm : ∀ a, T.accepted i a = true →
      Nonempty ((Y a).Measured (prior P.layout (width w.1) w.2)
        (RestrictionAudit.expand ρ) M m Lk.phase))
    (hl : l ⊆ m) (rp : Reply μ f M.target m) (hf : ∀ o ∈ μ.support, ¬ T.failure x A i o)
    (ht : ∀ o ∈ μ.support, ∀ I : Instruction α P.Index, I.anchor ∈ pool →
      I.cost P.layout.A (table ρ (f o)) (Lk.phase I) ≤ I.target P.layout.A (table ρ (f o))) :
    ∃ a, ∃ acc : T.accepted i a = true, ∀ o ∈ μ.support,
      (1:ℝ)/2^(T.rawOffer acc).depth *
        ((Y a).M (table ρ (f o)) (prior P.layout (width w.1) w.2) Lk.phase +
        (Y a).L (table ρ (f o)) Lk.phase / (A:ℝ)^2) ≤
      8 * sparseRate n * R.primaryBudget P w.1 w.2 (table ρ (f o)) := by
  obtain ⟨S⟩ := T.scores x hA i Y Lk.phase ha hm
  have eq (o : Ω) (ho : o ∈ μ.support) : (U.frame.V o).f = table ρ (f o) := by
    rw [U.table o (sub ho)]
    exact funext fun a => local_some _ _ _ a
  have good (o : Ω) (ho : o ∈ μ.support) (a : Fin L) (_ : T.accepted i a = true) :
      (Y a).good (U.frame.V o).f Lk.phase := by
    rw [eq o ho]
    intro I hI
    obtain ⟨J,hJ,rfl⟩ := List.mem_map.mp hI
    apply ht o ho
    rw [Instruction.anchor_anchor]
    exact hp a (List.mem_map_of_mem hJ)
  have hall (o : Ω) (ho : o ∈ μ.support) :=
    S.picked h hv hs (fun a _ => hb a) hl o (sub ho) (hf o ho) (good o ho)
  obtain ⟨o,ho⟩ := RelativeGain.Rows.nonempty μ
  obtain ⟨a,hpick,acc,_⟩ := hall o ho
  rw [← rp.same o ho] at hpick
  refine ⟨a,acc,?_⟩
  intro u hu
  obtain ⟨b,hb',_,hw⟩ := hall u hu
  rw [← rp.same u hu,hpick] at hb'
  cases Option.some.inj hb'
  rw [eq u hu] at hw
  exact hw

end
end SFM.LiveProgress.Reset.Design.Launch
