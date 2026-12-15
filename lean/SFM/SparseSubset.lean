module
public import SFM.SparseCellOffer

/-!
# Restricting a comparison to later retained rows

The law of each public draw is fixed before the invoice observations.
Restricting the support preserves the success event and the launch
certificate, since both statements are pointwise in the physical fee.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate Sparse Sparse.Parity BaseField Widths
open Kernels FiniteMenu FiniteMenu.Catalogue FiniteMenu.Parameters
open scoped Classical
noncomputable section

variable {V Ω σ κ α β : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d b : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  [LinearOrder β] {r : α ↪ β} {A : Frame P.layout r (scale P k) Ω}
  {β' : Type} [LinearOrder β'] {r' : α ↪ β'} {A' : Frame P.layout r' (scale P k) Ω}
  (Y : R.Plans P) (S : Sparse.Subdivision s b) {M : Global n}
  {proj : Finset P.Index → Addr n} {l : List (Addr n)}
  (E : R.Elections P Y S M proj l)
  (j : Entries V κ n) (i : R.Groups j) (w : Rows (n^2))
  (old : R.Word j i) (code : Fin M.letters)

def hitAt (f : Finset α → ℝ) (hf : IsSubmodular f) :=
  let g := Competitor.table P.layout.A f
  let h := Competitor.table_submodular P.layout.A hf (Competitor.partition_of_perm
    P.layout (.refl _)).separate
  let p := greedyBase P.layout.A (R.height j i) i.2 w P.layout.q P.layout.order f
  ∀ hp : 0 < (Y j).survey.bill g i w,
    Phase.Hit (E j i w).draw
      ((Y j).fresh i w (shifts (R.board P j i S).fresh.phases) h hp)
      (fun e => (Y j).profileValue i w s (R.fresh P j) (R.both P) (24*n^2*b)
        (Sparse.origin (n^2) (R.height j i)) (meshSize d / b) (R.height j i / b)
        g p (old e))
      (6 * budget (R.height j i) i.2 w P.layout.q g (R.fresh P j) (R.both P))
      (Plan.cutoff (R.stripTicks j i)) code

theorem hit_mono {o o' : Ω} (he : (A'.V o').f = (A.V o).f)
    (h : R.Hit P A Y S E j i w o old code) :
    R.Hit P A' Y S E j i w o' old code := by
  change R.hitAt P Y S E j i w old code _ (A.V o).submodular at h
  change R.hitAt P Y S E j i w old code _ (A'.V o').submodular
  exact (show ∀ f, ∀ hf : IsSubmodular f, f = (A.V o).f →
    R.hitAt P Y S E j i w old code f hf from by rintro _ _ rfl; exact h) _ _ he

theorem eligible_mono (valid : R.Eligible P A Y S M proj l E)
    (h : ∀ o ∈ A'.ν.support, ∃ u ∈ A.ν.support, (A'.V o).f = (A.V u).f) :
    R.Eligible P A' Y S M proj l E := by
  intro o ho j i w
  obtain ⟨u,hu,he⟩ := h o ho
  have eq : oracle A' o = oracle A u := by rw [oracle,oracle,he]
  exact (show ∀ f, ∀ hf : IsSubmodular f, f = oracle A u → (E j i w).Valid hf from by
    rintro _ _ rfl; exact valid u hu j i w) _ _ eq

end
end SFM.LiveProgress.Reset.Design

