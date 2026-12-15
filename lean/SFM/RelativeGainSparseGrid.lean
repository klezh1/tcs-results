module
public import SFM.RelativeGainSparse
public import SFM.RelativeGainDyadic
public import SFM.FiniteMenuPaidFrame

/-!
# The live sparse grid from the addresses paid for strip sampling

In occupied windows the measured mass uses one of the already purchased
four-corner readings. Every other window has zero mass on the entire
retained support, even if its selected ticket is arbitrary.
-/

@[expose] public section
namespace SFM
open Finset Slab LiveProgress PressureAssembly RelativeGain MeasuredSample
open Sparse Sparse.Parity
open scoped Classical
noncomputable section

namespace LiveProgress.Site.Measurements

variable {n : ℕ} {α ι σ β Ω : Type} [DecidableEq α] [DecidableEq ι]
    [Fintype α] [Fintype ι] [Fintype σ] [LinearOrder β]
    {D : Layout α ι σ} {r : α ↪ β} {t : Slab.Scale ι}
    {ν : SlabSlack.Law Ω} {f : Ω → Finset (Fin n) → ℝ}
    {l : List (Finset (Fin n))} {ρ : RestrictionAudit.Labels (Fin n) α}
    (M : FiniteMenu.Global n) {H : Site ν f M.target l ρ D}
    (V : H.Measurements r t)
    {K m k : ℕ} {R : ℕ → ℝ} {h : ℕ → ℕ} {U : Finset ι}
    {φ : ℕ → ι → ℝ} {ζ δ : ℝ} (P : Plan D.q φ K m h R ζ U δ k)

open Repair FiniteMenu
variable (Q : P.Decision V.frame.ν.support (oracle V.frame)) (i : Families K)

theorem sparse_paid (j : Rows m)
    (hp : j ∈ occupied U D.q (R i.1) m i.2 →
      P.addresses i j (Masks.project ρ D.A) ⊆ l.toFinset) :
    LiveProgress.Reply.Paid (ν := V.frame.ν) (f := f) (l := l) M.measured
      ((Plan.windows V.frame Q i).mass j) := by
  by_cases hj : j ∈ occupied U D.q (R i.1) m i.2
  · refine ⟨_, ?_, P.paid i j _ (hp hj) (Q.ticket i j) 1, ?_⟩
    · apply M.profiles le_rfl le_rfl
      let A := leftMask D.q (φ i.1) (P.strips i j) (Q.ticket i j)
      let B := rightMask D.q (φ i.1) (P.strips i j) (Q.ticket i j)
      exact mass_mem (profile_mem (Masks.project ρ D.A)
        (fun _ : Fin 1 => A) (fun _ => B) (fun _ => 1)
        (fun _ => by omega) (by rw [Fintype.card_fin]; omega)) 0
    intro o ho
    change _ = P.mass i j (oracle V.frame o) (Q.ticket i j)
    rw [sparse_table M V o ho, mixed_eval _ _ _ _ _ (f o (RestrictionAudit.expand ρ ∅)),
      Nat.cast_one,one_mul]
    rfl
  refine ⟨_, M.zero_in, const_supported _, fun o _ => ?_⟩
  change _ = P.mass i j (oracle V.frame o) (Q.ticket i j)
  rw [eval_const, Rat.cast_zero,
    P.zero_mass i j (oracle_submodular V.frame o) (P.blank _ i hj)]

theorem sparse_grid {s : Budget.Scale} (hn : s.n = n)
    (hpaid : V.frame.PaidTerms M f l) (hM : 3 ≤ M.bound) (hm : m+1 ≤ M.bound)
    (hd : 2^(Plan.cutoff (h i.1)) ≤ M.bound)
    (paid : ∀ j ∈ occupied U D.q (R i.1) m i.2,
      P.addresses i j (Masks.project ρ D.A) ⊆ l.toFinset)
    (hl : ∀ o ∈ V.frame.ν.support, 0 ≤ (Plan.windows V.frame Q i).weighted o)
    (hu : ∀ o ∈ V.frame.ν.support,
      (Plan.windows V.frame Q i).weighted o ≤ s.n ^ 10 * V.frame.θ o) :
    (Plan.windows V.frame Q i).Grid s := by
  apply Frame.Windows.measured_grid _ hn H.reply hpaid hM (c := 1) zero_lt_one
    M.listed_one ((Fintype.card_fin _).trans_le hm) _ (fun j =>
      sparse_paid M V P Q i j (paid j)) hl hu
  intro j
  obtain ⟨a,ha,he⟩ := Plan.in_menu V.frame Q M i hd j
  exact ⟨a,ha,by rw [one_mul,he]⟩

end LiveProgress.Site.Measurements
end
end SFM
