module

public import SFM.FiniteMenuStockSize
public import SFM.SparsePublic

/-!
# Sparse trial words on the same alphabet as primary words

Choosing the phase set does not change the observations available
to the pilot or the coefficient stock used by the final comparison.
-/

@[expose] public section
namespace SFM.Sparse.Parity.Plan
open Finset Widths Folds Repair Kernels FiniteMenu SlabSlack BaseField
open FiniteMenu.Catalogue FiniteMenu.Parameters
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Y : Type*}
  {q : ι → ℝ} {K m k n : ℕ} {R : ℕ → ℝ} {h : ℕ → ℕ}
  {D : Finset ι} {φ : ℕ → ι → ℝ} {ζ δ : ℝ}
  (P : Plan q φ K m h R ζ D δ k) (i : Families K) (u : Rows m)
  (ν : SlabSlack.Law Y) (G : Global n) (proj : Finset ι → Addr n)
  {l : List (Addr n)}

theorem sparse_setup (hh : 4 * h i.1 ≤ G.bound) (hd : cutoff (h i.1) ≤ G.bound)
    (paid : P.addresses i u proj ⊆ l.toFinset) :
    Trial.Setup (joint (P.law i u) ν) (P.billForm i u proj)
      (fun x => P.twiceForm i u proj x.1) G.target G.aggregate G.numbers (cutoff (h i.1)) l := by
  have hs := (G.profiles (le_refl _) (le_refl _)).trans (G.measured_sums.trans G.sums_in)
  have ha : 8 * h i.1 ≤ 2 * G.bound+1 := by omega
  have hb : 4 * h i.1 ≤ G.bound+1 := by omega
  exact ⟨G.trials (Subset.refl _) (Subset.refl _) hd,
    hs (P.billForm_mem i u proj ha hb), fun t _ => hs (P.twiceForm_mem i u proj ha hb t.1),
    P.billForm_paid i u proj paid, fun t _ => P.twiceForm_paid i u proj paid t.1⟩

theorem sparse_control (hh : 4 * h i.1 ≤ G.bound) (hd : cutoff (h i.1) ≤ G.bound)
    (paid : P.addresses i u proj ⊆ l.toFinset) (hv : ν.support.card ≤ G.bound) :
    ∃ launch : Menu.Signs G.I → Bool × PublicDraw (Fin (repeats n) → P.Ticket i u × Y) G.letters,
      ∀ (w : Addr n → ℝ) (off : ℝ) (hf : IsSubmodular (fun A => w (proj A) - off)),
        let b := P.survey.bill (fun A => w (proj A) - off) i u
        let out := launch (observe G.target w l)
        (out.1 = true ↔ 0 < b) ∧
        ∀ hp : 0 < b, (P.sparse_setup i u ν G proj hh hd paid).Ready
          out.2 (P.fresh i u ν hf hp) w := by
  have hs := (G.profiles (le_refl _) (le_refl _)).trans (G.measured_sums.trans G.sums_in)
  obtain ⟨launch,hl⟩ := P.public_lottery i u ν proj
    (G.trials (Subset.refl _) (Subset.refl _) hd) hs (by omega) (by omega) paid
    (sparse_letters (n := n) (a := h i.1) (by omega) hv)
  refine ⟨launch, fun w off hf => ⟨(hl w off hf).1, fun hp => ?_⟩⟩
  exact Trial.Setup.ready _ (P.deck.bands _ i.1.isLt).tick
    (P.represents i u ν proj w off hf hp) (P.fresh_covers i u ν hf hp) ((hl w off hf).2 hp)

end
end SFM.Sparse.Parity.Plan
