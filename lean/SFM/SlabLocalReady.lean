module

public import SFM.SlabLocalOffer
public import SFM.LiveProgressObservation
public import SFM.CenterUpdateEdges

/-!
# Verifying the scalar grid and eligibility geometry of the slab test

The slab term in the measured scale bounds the unweighted total by a
polynomial multiple of the scale. The reply on the ordinary ratio grid
therefore controls this total even if an individual width is tiny.
-/

@[expose] public section
namespace SFM.SlabLocal
open Finset Slab LiveProgress FiniteMenu Kernels
open scoped Classical
noncomputable section

variable {α ι σ β Ω Q : Type} [Fintype α] [Fintype ι] [Fintype σ]
  [DecidableEq α] [DecidableEq ι] [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β}
  {s : Budget.Scale} {t : Slab.Scale ι} {A : Frame D r t Ω}

theorem ratio_cap (s : Budget.Scale) (hw : s.p (-31999681) ≤ t.w)
    (o : Ω) (ho : o ∈ A.ν.support) :
    total (A.V o) ≤ s.n ^ 10 * A.θ o := by
  have ht : t.w * total (A.V o) ≤ A.θ o := by
    rw [A.θ_eq]
    change A.slab o ≤ _
    exact (le_add_of_nonneg_left (A.nonneg o ho)).trans
      ((le_add_of_nonneg_right (A.endpoint_nn o)).trans
        (le_add_of_nonneg_right (mul_nonneg t.κ_pos.le (A.M_nn o ho))))
  have hl : 1 ≤ s.n ^ 10 * t.w := by
    rw [← InternalPrice.Rates.power]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hw (s.nn _))
    rw [s.mul,← s.pzero]
    exact s.mono (by decide)
  refine (le_mul_of_one_le_left (total_nonneg _) hl).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ht (pow_nonneg (zero_le_one.trans s.one_le) _)

variable [Fintype Q] {K F : Finset (Form Q)} {l : List Q} {f : Ω → Q → ℝ} {n : ℕ}

theorem Ready.measured (v : Reply A.ν f K l)
    (h : A.Positive) (hn : s.n = n) (hg : grid F (n ^ 10) (n ^ 202) ⊆ K)
    (hs : 1024 ≤ s.p 1) (hlo : s.p (-31999681) ≤ t.w) (hhi : t.w ≤ 2*s.p (-31999680))
    (hm : ∀ z, ((D.region z).card : ℝ) ≤ 2*s.p 32000)
    (hc : ∀ o ∈ A.ν.support, ∀ z, Calibrated (A.V o) z)
    (W : σ → Form Q) (hw : masses W ⊆ F) (hl : ∀ z, (W z).Supported l)
    (he : ∀ o ∈ A.ν.support, ∀ z, (W z).eval (f o) = (A.V o).L z)
    (hθ : Reply.Paid (ν := A.ν) (f := f) (l := l) F A.θ) :
    Ready s A := by
  refine ⟨hs,hhi,hm,hc,fun o ho u hu => ?_⟩
  have hW : Reply.Paid (ν := A.ν) (f := f) (l := l) F (fun i => 1 * total (A.V i)) := by
    refine ⟨totalForm W univ,total_mem hw univ,total_supported hl univ,fun i hi => ?_⟩
    simp only [eval_total,one_mul]
    exact sum_congr rfl fun z _ => he i hi z
  have hθ' : Reply.Paid (ν := A.ν) (f := f) (l := l) F (fun i => 1 * A.θ i) := by
    simpa only [one_mul] using hθ
  have hr : (0 : ℝ) + ((n ^ 212 : ℕ) : ℝ) * s.p (-6464000000) = s.n ^ 10 := by
    rw [zero_add, Nat.cast_pow, ← hn, ← InternalPrice.Rates.power, s.mul,
      ← InternalPrice.Rates.power]
    rfl
  refine le_trans (Resample.ratio_grid (h o ho) (h u hu)
    (s.nn (-6464000000)) (n ^ 212) (a := 0) ?_ ?_ ?_ ?_ ?_) (s.mono (by decide))
  · rw [zero_mul]; exact total_nonneg _
  · rw [zero_mul]; exact total_nonneg _
  · rw [hr]; exact ratio_cap s hlo o ho
  · rw [hr]; exact ratio_cap s hlo u hu
  · intro j hj
    simpa only [zero_add] using v.ratio_signs hn hg zero_lt_one hW hθ' o ho u hu j hj

end
end SFM.SlabLocal

namespace SFM.CenterUpdate.Current.Active
open Finset SlabLocal Interleave Slab
open scoped Classical
noncomputable section

variable {V Ω σ κ α : Type} [Fintype V] [Fintype Ω] [Fintype κ] {s : Budget.Scale}
    {H : Current s V Ω σ κ} [Fintype α] [DecidableEq α] (P : H.Active α)

theorem slab_labels (z : H.Survivor) :
    ((P.layout.region z).card : ℝ) ≤ 2*s.p 32000 := by
  rw [P.layout_region]
  exact (P.region_bound z).trans (le_mul_of_one_le_left (s.nn _) one_le_two)

theorem slab_separation :
    Separation s P.layout H.now.law H.now.G (fun i => H.now.X (P.vertex i)) := by
  constructor
  intro c
  obtain ⟨i,hi,hx⟩ := (mem_cover_iff P.layout.A (P.layout.atoms c.slab) c.i).mp c.i.property
  obtain ⟨j,hj,hy⟩ := (mem_cover_iff P.layout.A (P.layout.atoms c.slab) c.j).mp c.j.property
  have hne : i ≠ j := by
    rintro rfl
    exact (mem_pairs.mp c.separated)
      ((P.layout.same i c.i hx).trans (P.layout.same i c.j hy).symm)
  have h := P.slab_signal hi hj hne hx hy
  exact ⟨h.1,h.2 true⟩

end
end SFM.CenterUpdate.Current.Active
