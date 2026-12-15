module

public import SFM.PriceTransportBinning

/-!
# Grouped prices are local to the plain bin

A live representative of a mask signature always lies in its own
plain bin. Embedding the prices of all bins back into the full
alphabet preserves absolute mass exactly. In particular the number
of bins does not affect the cap in this step.
-/

@[expose] public section
namespace SFM.PriceTransport.Binning
open Finset Travel MeasuredSample
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ι → ℕ}
    {τ : ℕ → Type} [∀ b, Fintype (τ b)] [∀ b, DecidableEq (τ b)]
    {e : ∀ b, τ b ↪ ι} (he : ∀ b i, (∃ j, e b j = i) ↔ k i = b)

include he

omit [DecidableEq ι] [∀ b, DecidableEq (τ b)] in
theorem partition (y : ι → ℝ) :
    ∑ b ∈ MeasuredSample.Mesh.occupied k, ∑ j, y (e b j) = ∑ i, y i := by
  have aux (b : ℕ) : ∑ j, y (e b j) = ∑ i, if k i = b then y i else 0 := by
    rw [← sum_filter]
    have hr : univ.filter (fun i => k i = b) = univ.map (e b) := by
      ext i
      simp [member he]
    rw [hr,sum_map]
  simp_rw [aux]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by
    rw [sum_ite_eq,ite_eq_left (MeasuredSample.Mesh.occupied_mem k i)]

variable {r : ι → Option ι} {u : ∀ b, τ b → Option (τ b)}
    (hr : ∀ i j, r i = some j → k i = k j)
    (hu : ∀ b i j, u b i = some j ↔ r (e b i) = some (e b j))

include hr hu

theorem group_local (y : ι → ℝ) (b : ℕ) (j : τ b) :
    group (u b) (y ∘ e b) j = group r y (e b j) := by
  have ht := (he b _).mp ⟨j,rfl⟩
  unfold group pushed
  refine Eq.trans ?_ (sum_subset (s₁ := univ.map (e b)) (subset_univ _) ?_)
  · rw [sum_map]
    exact sum_congr rfl fun l _ => by simp only [Function.comp_apply,hu]
  · intro i _ hi
    rw [member he] at hi
    exact ite_eq_right (fun heq => hi ((hr _ _ heq).trans ht))

theorem mass_sum (y : ι → ℝ) :
    ∑ b ∈ MeasuredSample.Mesh.occupied k, mass (u b) (y ∘ e b) = mass r y := by
  simp only [mass,group_local he hr hu]
  exact partition he (fun i => |group r y i|)

def inject {σ : Type} [Fintype σ] (e : σ ↪ ι) (y : σ → ℝ) (x : ι) :=
  ∑ j, if e j = x then y j else 0

theorem group_sum (y : ι → ℝ) (x : ι) :
    ∑ b ∈ MeasuredSample.Mesh.occupied k,
      inject (e b) (group (u b) (y ∘ e b)) x = group r y x := by
  have h : ∀ b, inject (e b) (group (u b) (y ∘ e b)) x =
      ∑ j, if e b j = x then group r y (e b j) else 0 := by
    intro b
    simp only [inject,group_local he hr hu]
  simp_rw [h]
  exact (partition he (fun i => if i = x then group r y i else 0)).trans
    (by simp)

end
end SFM.PriceTransport.Binning
