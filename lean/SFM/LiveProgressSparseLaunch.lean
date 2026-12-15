module

public import SFM.LiveProgressLaunch
public import SFM.LiveProgressMeasure

/-!
# Sparse trials from the physical candidate type

Only occupied strips need to have paid addresses. The other rectangles
cost zero, and their empty masks use the pinned baseline address.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Slab LiveProgress PressureAssembly RelativeGain MeasuredSample RestrictionAudit
open Sparse Sparse.Parity
open scoped Classical
noncomputable section

variable {n T : ℕ} {s : Budget.Scale}
    {Ω β σ ι I γ η : Type} [Fintype Ω] [Fintype σ] [Fintype ι]
    [Fintype γ] [Fintype η] [DecidableEq γ] [DecidableEq η]
    [DecidableEq ι] [LinearOrder β] {H : Ground n → Type}
    (M : FiniteMenu.Global n) (x : Ω → {f : SetAt n → ℝ // IsSubmodular f})
    (B : Type) [Fintype B] (u : Node T Ω H) (hu : u.positive)
    {g : Ground n} (E : Epoch g Ω) (ha : E.admitted (u.rows hu) s)
    {D : Layout (Fin E.restriction.size) ι σ} {r : Fin E.restriction.size ↪ β}
    {t : Slab.Scale ι}
    (C : Site.Reached (supported (u.rows hu) E.keep (E.retained_pos _ s ha))
      (fun a => (x a).val) M.target u.paid E.restriction D)
    (V : C.site.Measurements r t)
    {K k : ℕ} {R : ℕ → ℝ} {h : ℕ → ℕ} {U : Finset ι}
    {φ : ℕ → ι → ℝ} {ζ δ : ℝ} {P : Plan D.q φ K (n^2) h R ζ U δ k}
    {Q : P.Decision V.frame.ν.support (oracle V.frame)}
    {i : Families K} {pos : V.frame.Positive}
    {J : I → Type} {S : ∀ i, V.frame.Setting (J i)}
    {L : Side (Fin E.restriction.size) ι (Rows (n^2)) γ}
    {V' : Side (Fin E.restriction.size) ι (Rows (n^2)) η} {N : ℕ} {q : ℝ}
    (Z : (Plan.windows V.frame Q i).ProbeLayout pos S L V' N q)

theorem offer_sparse (hn : s.n = n) (ht : ((source T Ω H).now u).time ≤ T)
    (hb : ∃ b, ∀ a, E.keep a ↔ ∀ j, b ≤ j → j ≤ ((source T Ω H).now u).time →
      ¬ ((source T Ω H).now u).fresh j a)
    (hs : E.Stable (fun a => designated (x a).val) (u.rows hu) s)
    (hp : ∀ U ∈ complete D E.restriction.labels, U ∈ u.paid)
    (hW : n^2+1 ≤ M.bound)
    (hd : 2^(Plan.cutoff (h i.1)) ≤ M.bound)
    (sides : Plan.Sides V.frame Q i L V' q)
    (hc : ∀ j ∈ occupied U D.q (R i.1) (n^2) i.2,
      P.addresses i j (Masks.project E.restriction.labels D.A) ⊆ u.paid.toFinset) :
    Z.Launched s (testsAt M x B s u hu) := by
  have hz := probe_size hn
  have hm : n^2 + 1 ≤ n^44 := by
    have hp : 0 < n := by omega
    have he := Nat.pow_le_pow_right hp (show 3 ≤ 44 by decide)
    have hv := Nat.mul_le_mul_left (n^2) hz
    rw [show (3 : ℕ) = 2 + 1 by decide,pow_succ] at he
    have : 0 < n^2 := pow_pos hp _
    omega
  apply offer_probe M x B u hu E ha C V Z hn ht hb hs hp
    ((Fintype.card_fin _).trans_le hW) ((Fintype.card_fin _).trans_le hm)
    (Plan.in_menu V.frame Q M i hd)
  intro z v j
  exact (Plan.rectangle_paid V.frame Q i j E.restriction.labels u.paid
    (sides.left j z) (sides.right j v) (hc j)).1

end
end SFM.Prior.Control
