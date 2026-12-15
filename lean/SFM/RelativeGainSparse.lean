module
public import SFM.RelativeGainMasks
public import SFM.RelativeGainEpoch
public import SFM.SparseOrientation
public import SFM.SparseReply

/-!
# Sparse strip decisions and probe launches on a physical minor

The same history that selects a ticket in every occupied row supports
every subsequent weighted window lottery. There are no extra queries
to check its activation, its denominator or a blank row.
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

theorem sparse_table (o : Ω) (ho : o ∈ ν.support) :
    oracle V.frame o =
      fun S => f o (Masks.project ρ D.A S) - f o (RestrictionAudit.expand ρ ∅) := by
  funext S
  rw [oracle, Competitor.table, V.table o ho, FiniteMenu.local_some]
  rfl

theorem sparse_decision
    (hh : ∀ i : Families K, 2^(Plan.cutoff (h i.1)) ≤ M.bound)
    (paid : ∀ i, ∀ j ∈ occupied U D.q (R i.1) m i.2,
      P.addresses i j (Masks.project ρ D.A) ⊆ l.toFinset) :
    Nonempty (P.Decision V.frame.ν.support (oracle V.frame)) := by
  have hw (i : Families K) : 8 * h i.1 ≤ M.bound :=
    (Nat.le_pow_clog (by decide : 1 < 2) _).trans (hh i)
  have hd (i : Families K) : Plan.cutoff (h i.1) ≤ M.bound :=
    (Nat.lt_two_pow_self (n := Plan.cutoff (h i.1))).le.trans (hh i)
  apply P.decide_reply (Masks.project ρ D.A) H.reply
    (M.trials (M.measured_sums.trans M.sums_in) (empty_subset _) le_rfl)
    (M.profiles le_rfl le_rfl)
    (fun i => by have := hw i; omega) (fun i => by have := hw i; omega) hd
    (fun o _ => oracle_submodular V.frame o) _ paid
  exact fun o ho => ⟨_, sparse_table M V o ho⟩

end LiveProgress.Site.Measurements

namespace RestrictionAudit.Epoch

open LiveProgress.Frame.Windows.ProbeLayout InformationCost InternalPrice.Rates

variable {n : ℕ} {Ω β σ ι I γ η : Type} [Fintype Ω] [Fintype σ] [Fintype ι]
    [Fintype γ] [Fintype η] [DecidableEq γ] [DecidableEq η]
    [DecidableEq ι] [LinearOrder β]
    {g : Ground n} (E : Epoch g Ω) {μ : Resample.Law Ω} {s : Budget.Scale}
    (ha : E.admitted μ s)
    (v : Ω → {f : Finset (Fin n) → ℝ // IsSubmodular f})
    (M : FiniteMenu.Global n) {paid : List (Finset (Fin n))}
    {D : Layout (Fin E.restriction.size) ι σ} {r : Fin E.restriction.size ↪ β} {t : Slab.Scale ι}
    (H : Site.Reached (supported μ E.keep (E.retained_pos μ s ha))
      (fun a => (v a).val) M.target paid E.restriction D)
    (V : H.site.Measurements r t)
    {K m k : ℕ} {R : ℕ → ℝ} {h : ℕ → ℕ} {U : Finset ι}
    {φ : ℕ → ι → ℝ} {ζ δ : ℝ} {P : Sparse.Parity.Plan D.q φ K m h R ζ U δ k}
    {Q : P.Decision V.frame.ν.support (oracle V.frame)}
    {i : Families K} {pos : V.frame.Positive}
    {J : I → Type} {S : ∀ i, V.frame.Setting (J i)}
    {L : Side (Fin E.restriction.size) ι (Sparse.Parity.Rows m) γ}
    {T : Side (Fin E.restriction.size) ι (Sparse.Parity.Rows m) η} {N : ℕ} {q : ℝ}
    (C : (Sparse.Parity.Plan.windows V.frame Q i).ProbeLayout pos S L T N q)
    {Draw Data : Type} [Fintype Draw]
    {horizon time : ℕ} (wt : ℕ → Ω → ℝ) (erase : ℕ → Ω → Prop)
    (next : L.Draw × T.Draw → Physical.Continue Ω (Finset (Fin n)) (Kernels.Menu.Signs M.I)
      Draw (Pick L T) Data M.observation.Label)

theorem launch_sparse (hn : s.n = n) (ht : time ≤ horizon)
    (hw : ∀ a, μ.p a = wt time a / ∑ c, wt time c) (hw₀ : ∀ a, 0 ≤ wt time a)
    (hb : ∃ b, ∀ a, 0 < μ.p a → (E.keep a ↔ ∀ j, b ≤ j → j ≤ time → ¬ erase j a))
    (hs : E.Stable (fun a => designated (v a).val) μ s)
    (hp : ∀ U ∈ complete D E.restriction.labels, U ∈ paid)
    (hW : m+1 ≤ M.bound)
    (hd : 2^(Sparse.Parity.Plan.cutoff (h i.1)) ≤ M.bound)
    (sides : Sparse.Parity.Plan.Sides V.frame Q i L T q)
    (hc : ∀ j ∈ occupied U D.q (R i.1) m i.2,
      P.addresses i j (Masks.project E.restriction.labels D.A) ⊆ paid.toFinset) :
    let K := M.observation.exactProblem IsSubmodular
    let X := RestrictionAudit.bits (fun a => designated (v a).val)
    ∃ p : L.Draw × T.Draw → Tree M.observation (Pick L T) paid (calls ι)
        (LiveProgress.Frame.Windows.ProbeLayout.bits ι (Sparse.Parity.Rows m)),
      C.recording.Launch s (InformationCost.Plan.tests K v
        (fun z => Physical.stage K v (p z) (wt time) H.site.incumbent (next z))
        (fun _ => calls ι) paid μ X (rowRecords X wt erase s n horizon time)
        (s.p (-960000)) s.n) := by
  apply E.launch_supported ha v M H V C wt erase next hn ht hw hw₀ hb hs hp
    ((Fintype.card_fin _).trans_le hW) (Sparse.Parity.Plan.in_menu V.frame Q M i hd)
  intro z u j
  exact (Sparse.Parity.Plan.rectangle_paid V.frame Q i j E.restriction.labels paid
    (sides.left j z) (sides.right j u) (hc j)).1

end RestrictionAudit.Epoch
end
end SFM
