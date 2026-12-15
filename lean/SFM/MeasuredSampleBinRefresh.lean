module

public import SFM.MeasuredSampleRefresh
public import SFM.PriceTransportBundle

/-!
# Incremental installation of score-bin records

A new occupied bin is either rebuilt or matched to a stored earlier
bin that has the same local data. The indices and carriers can vary
between invocations. Only the rebuilt bins contribute calls, signals
and fresh calibration risk.
-/

@[expose] public section
namespace SFM.MeasuredSample.Mesh.Bin.Refresh

open Finset PriceTransport
open scoped Classical
noncomputable section

variable {α β δ : Type} [Fintype α] [DecidableEq α] [LinearOrder β] [LinearOrder δ]
    {τ σ : ℕ → Type} [∀ b, Fintype (τ b)] [∀ b, DecidableEq (τ b)]
    [∀ b, Fintype (σ b)] [∀ b, DecidableEq (σ b)]
    {h l : History α} {n L R k J P d : ℕ} {C : ℝ}
    {S T D : Finset ℕ} {p : ∀ b, Bin α (τ b) β δ} {q : ∀ b, Bin α (σ b) β δ}
    {good : Table α → Prop}

/-- Allow different carrier families, requiring an actual proof of
equality of the indexed carriers at a reused pair. -/
inductive Unchanged {α β δ : Type} [DecidableEq α] [LinearOrder β] :
    {ι : Type} → [Fintype ι] → [DecidableEq ι] → Bin α ι β δ →
    {κ : Type} → [Fintype κ] → [DecidableEq κ] → Bin α κ β δ → Prop
  | same {ι : Type} [Fintype ι] [DecidableEq ι] {u v : Bin α ι β δ}
      (hu : Repair.SameBin u v) : Unchanged u v

omit [Fintype α] [LinearOrder δ] in
theorem Unchanged.fin {m m' : ℕ} (hm : m = m')
    (u : Bin α (Fin m) β δ) (v : Bin α (Fin m') β δ)
    (hu : Repair.SameBin (hm ▸ u) v) : Unchanged u v := by
  subst m'
  exact .same hu

theorem Unchanged.use {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {u : Bin α ι β δ} {v : Bin α κ β δ} (hu : Unchanged u v)
    {a : Records ι} (ha : u.Stocked L R k h a)
    (hg : ∀ f, good f → u.Correct f a L) :
    Reusable h (v.Stocked L R k) (fun f y => v.Correct f y L) good := by
  cases hu with
  | same he => exact ha.reusable he hg

def Clean (S D : Finset ℕ) (p : ∀ b, Bin α (τ b) β δ)
    (L R k : ℕ) (h : History α) (good : Table α → Prop) :=
  ∀ b ∈ S, b ∉ D → Reusable h ((p b).Stocked L R k) (fun f y => (p b).Correct f y L) good

theorem clean {a : Bundle.Records σ} (ha : Bundle.Stored T q L R k h a)
    (matchBin : ∀ b ∈ S, b ∉ D → ∃ j ∈ T, Unchanged (q j) (p b)) :
    Clean S D p L R k h (fun f => Bundle.Correct T q L f a) := by
  intro b hb hd
  obtain ⟨j,hj,hj'⟩ := matchBin b hb hd
  exact hj'.use (ha.1 j hj) (fun _ hg => hg j hj)

variable (u : ∀ b ∈ S, Rate (τ b) n L J C)
    (hc : ∀ b ∈ S, (occupied (p b).key).card ≤ P)
    (hR : 16 ≤ R) (hk : (L : ℝ) * C ≤ k)
include u hc hR hk

theorem patch (hd : (S ∩ D).card ≤ d) (hr : Clean S D p L R k h good) :
    ∃ v, Timed h (d * maxSetup L R k P) (d * maxSetupBits n L R k P)
      (Ticket (Bundle.Stored S p L R k)) v ∧
      ∀ f, IsSubmodular f → v f (miss (fun y => good f → Bundle.Correct S p L f y)) ≤
        d * (P * (n : ℝ)^(-C)) := by
  obtain ⟨v,hv,hv'⟩ := Bundle.install (h := h) (S := S ∩ D) (p := p)
    (fun b hb => u b (mem_inter.mp hb).1) (fun b hb => hc b (mem_inter.mp hb).1) hR hk
  obtain ⟨w,hw,hw'⟩ := Reusable.patch (S := S) (D := D) (U := fun b => Records (τ b))
    (v := v) (q := (S ∩ D).card * maxSetup L R k P)
    (b := (S ∩ D).card * maxSetupBits n L R k P)
    (ε := (S ∩ D).card * (P * (n : ℝ)^(-C))) (E := fun b => (p b).Stocked L R k)
    (P := fun b f y => (p b).Correct f y L) (Bundle.blank τ) hr hv hv'
  exact ⟨w,hw.mono (Nat.mul_le_mul_right _ hd) (Nat.mul_le_mul_right _ hd),
    fun f hf => (hw' f hf).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (by positivity))⟩

theorem repair {a : Bundle.Records σ} (ha : Bundle.Stored T q L R k h a)
    (matchBin : ∀ b ∈ S, b ∉ D → ∃ j ∈ T, Unchanged (q j) (p b))
    (hd : D.card ≤ d) :
    ∃ v, Timed h (d * maxSetup L R k P) (d * maxSetupBits n L R k P)
      (Ticket (Bundle.Stored S p L R k)) v ∧
      ∀ f, IsSubmodular f →
        v f (miss (fun y => Bundle.Correct T q L f a → Bundle.Correct S p L f y)) ≤
          d * (P * (n : ℝ)^(-C)) :=
  patch u hc hR hk ((card_le_card inter_subset_right).trans hd) (clean ha matchBin)

end
end SFM.MeasuredSample.Mesh.Bin.Refresh
