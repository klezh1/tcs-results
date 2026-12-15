module

public import SFM.SlabLocalReady
public import SFM.SlabLocalCorners
public import SFM.RelativeGainNode
public import SFM.RestrictionAuditSite

/-!
# The slab test on the retained visit

All common signs are read from the ordinary paid history. Deleting the
zero-probability rows of the retention event leaves every separation
inequality unchanged. This makes the physical test available on the
exact support used for the visit.
-/

@[expose] public section
namespace SFM.SlabLocal
open Finset Slab Resample Movement RestrictionAudit LiveProgress FiniteMenu
open scoped Classical
noncomputable section

variable {s : Budget.Scale} {n : ℕ} {α ι σ Ω : Type}
    [Fintype Ω] [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]

theorem Separation.supported {D : Layout α ι σ} {μ : Law Ω} {G : Ω → Prop}
    {X : α → Ω → Bool} (h : Separation s D μ G X) :
    Separation s D μ (trim μ G) X := by
  constructor
  intro c
  have ho : prob μ.p (oriented (trim μ G) (X c.i.val) (X c.j.val) true) =
      prob μ.p (oriented G (X c.i.val) (X c.j.val) true) := by
    unfold prob
    refine sum_congr rfl fun a _ => ?_
    rcases (μ.nonneg a).eq_or_lt with ha | ha
    · rw [← ha,zero_mul,zero_mul]
    · simp [oriented,flag,trim,ha]
  rw [ho,trim_prob,trim_gap]
  exact h.signal c

theorem offer_bounds {k : ℕ} (hn : s.n = n) (hk : k ≤ n) (hs : 1024 ≤ s.p 1) :
    1 ≤ allowance s ∧ (allowance s : ℝ) ≤ s.n^2 ∧ allowance s + k + 1 ≤ n^50 := by
  have hn' : (allowance s : ℝ) ≤ s.n := (allowance_le s).trans
    ((s.mono (by decide : (192000 : ℤ) ≤ 32000000)).trans_eq s.unit)
  have hl : 2 ≤ n := by
    have h : (2 : ℝ) ≤ n := (show (2:ℝ) ≤ 1024 by norm_num).trans
      (hs.trans ((s.mono (by decide : (1:ℤ) ≤ 32000000)).trans_eq (s.unit.trans hn)))
    exact_mod_cast h
  refine ⟨Nat.le_floor ?_,hn'.trans (le_self_pow₀ s.one_le (by decide : 2 ≠ 0)),?_⟩
  · rw [Nat.cast_one]
    exact (show (1:ℝ) ≤ 1024 by norm_num).trans (hs.trans (s.mono (by decide)))
  · have h := Nat.cast_le.mp (hn'.trans_eq hn)
    have hh : 3 ≤ n^2 := by nlinarith only [hl]
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 3 ≤ 50))
    rw [pow_succ]
    exact le_trans (by omega : allowance s + k + 1 ≤ 3*n) (Nat.mul_le_mul_right _ hh)

variable [Fintype σ] {β : Type} [LinearOrder β] {g : Ground n} {E : Epoch g Ω}
    {D : Layout (Fin E.restriction.size) ι σ} {r : Fin E.restriction.size ↪ β}
    {t : Slab.Scale ι} {ν : SlabSlack.Law Ω} {M : Global n} {l : List (Finset (Fin n))}
    {f : Ω → Finset (Fin n) → ℝ}
    (H : Site.Reached ν f M.target l E.restriction D)
    (V : H.site.Measurements r t)

omit [Fintype Ω] in
theorem at_visit (h : V.frame.Positive) (hn : s.n = n) (hk : Fintype.card σ ≤ n)
    (hs : 1024 ≤ s.p 1) (hlo : s.p (-31999681) ≤ t.w) (hhi : t.w ≤ 2*s.p (-31999680))
    (hm : ∀ z, ((D.region z).card : ℝ) ≤ 2*s.p 32000)
    (W : σ → Kernels.Form (Finset (Fin n))) (hw : ∀ z, W z ∈ M.measured)
    (hl : ∀ z, (W z).Supported l)
    (hcal : ∀ a ∈ ν.support, Valid E.restriction.labels D (f a) (H.L a) ∧
      ∀ z, (W z).eval (f a) = H.L a z)
    (hθ : Reply.Paid (ν := ν) (f := f) (l := l) M.decisions V.frame.θ) :
    Ready s V.frame ∧
    (∀ a ∈ ν.support, Realizes (expand E.restriction.labels) (f a) (V.frame.V a)) ∧
    (∀ a ∈ ν.support, ∃ c : ℝ, 0 < c ∧ ∀ z, (W z).eval (f a) = c * (V.frame.V a).L z) := by
  have he (o : Ω) (ho : o ∈ ν.support) (z : σ) :
      (W z).eval (f o) = (V.frame.V o).L z := by
    change _ = (H.site.visit r o).L z
    rw [H.site.visit_at r o ho]
    exact (hcal o ho).2 z
  have hc (o : Ω) (ho : o ∈ ν.support) (z : σ) : Calibrated (V.frame.V o) z := by
    change Calibrated (H.site.visit r o) z
    rw [H.site.visit_at r o ho]
    exact (hcal o ho).1.lower z
  have hW : masses W ⊆ M.decisions :=
    (masses_subset (fun z => step_subset M.measured M.numbers (hw z))
      (hk.trans M.ground_le)).trans (M.sums_in.trans M.aggregate_decisions)
  refine ⟨Ready.measured H.reply h hn M.grid_in hs hlo hhi hm hc W hW hl he hθ,?_,
    fun o ho => ⟨1,zero_lt_one,fun z => by rw [one_mul]; exact he o ho z⟩⟩
  intro o ho
  change Realizes _ _ (H.site.visit r o)
  rw [H.site.visit_at r o ho]
  exact fun _ => rfl

end
end SFM.SlabLocal
