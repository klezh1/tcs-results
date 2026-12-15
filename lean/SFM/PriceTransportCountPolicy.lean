module

public import SFM.PriceTransportRealized
public import SFM.RepairMeasuredPartial

/-!
# A measured menu for the count sort

One branch pays for three new minor evaluations per binary-search
level. All other inputs are measured from the existing tie and bin
upper-count prefixes. There is no merge tree and no per-count query
after calibration.
-/

@[expose] public section
namespace SFM.PriceTransport.CountMotion

open Finset MeasuredSample CountSort SignBase
open scoped Classical
noncomputable section

variable {α ι β : Type} [Fintype α] [Fintype ι] [DecidableEq ι] [LinearOrder β]
  {r : ι ↪ β} {k site : ι → ℕ} {G : Table α → Table ι} {h : History α}

/-- Measurements at the existing address list. The only fresh
primitive needed is a single query for an arbitrary minor value. -/
structure Journal (h : History α) (r : ι ↪ β) (site k : ι → ℕ)
    (G : Table α → Table ι) : Prop where
  sites : ∀ i j, r i < r j → site j ≤ site i
  sorted : ∀ i j, r i < r j → site i = site j → k j ≤ k i
  normalized : ∀ f, G f ∅ = 0
  ties : ∀ i d, Measured h (fun f => G f (Repair.through site k (site i) d))
  ends : ∀ c, Measured h (fun f => G f (top k c))
  fresh : ∀ P, ∃ a : Finset α, ∀ l : History α, h ⊆ l → a ∈ l →
    Measured l (fun f => G f P)

variable (j : Journal h r site k G)
include j

theorem Journal.budget_measured (z : ℕ × Bool) : Measured h (budget r k G z) := by
  have hp : Bisect.Prefix r univ := fun _ _ _ _ => mem_univ _
  have hu : Measured h (fun f => G f univ) := by
    simpa [top] using j.ends 0
  have hm (d : ℕ) : Measured h (fun f => ∑ i ∈ univ ∩ top k d, greedyOn r (G f) univ i) :=
    Repair.measured_partial j.sites j.sorted hp hu j.ties d
  have he : budget r k G z = cumulative r k G z univ :=
    funext fun f => budget_eq r k G z f (j.normalized f)
  rw [he]
  rcases z with ⟨c,_|_⟩
  · have h₁ : Measured h (fun f => G f (univ ∩ top k c)) := by simpa using j.ends c
    exact h₁.sub (hm c)
  · have hsub : top k (c+1) ⊆ top k c := fun i hi =>
      (mem_top _ _ _).mpr ((Nat.le_succ c).trans ((mem_top _ _ _).mp hi))
    have h₁ : Measured h (fun f => G f (univ ∩ top k c)) := by simpa using j.ends c
    have h₂ : Measured h (fun f => G f (univ ∩ top k c ∪ top k (c+1))) := by
      simp only [univ_inter,union_eq_left.mpr hsub]
      exact j.ends _
    exact ((h₁.sub (hm (c+1))).sub h₂).add (j.ends _)

theorem Journal.cap_measured : Measured h (cap r k G) :=
  Choice.measured_sum (w := budget r k G) (fun z _ => j.budget_measured z)

theorem Journal.reader (z : ℕ × Bool) : Bisect.Reader h r (weight r k G z) 3 := by
  intro P hp
  obtain ⟨a,ha⟩ := j.fresh P
  obtain ⟨b,hb⟩ := j.fresh (P ∩ top k z.1)
  obtain ⟨c,hc⟩ := j.fresh (P ∩ top k z.1 ∪ top k (z.1+1))
  let l := [a,b,c] ++ h
  have hl : h ⊆ l := List.subset_append_right _ _
  refine ⟨[a,b,c], le_rfl, ?_⟩
  have he : (fun f => ∑ i ∈ P, weight r k G z i f) = cumulative r k G z P :=
    funext fun f => prefix_sum r k G z P hp f (j.normalized f)
  rw [he]
  have hm := Repair.measured_cumulative j.sites j.sorted hp
    (ha _ hl (by simp [l])) (fun i d => (j.ties i d).mono hl) z.1
    (hb _ hl (by simp [l])) (hc _ hl (by simp [l])) ((j.ends _).mono hl)
  rcases z with ⟨_,_|_⟩
  · exact hm.1
  · exact hm.2

variable [DecidableEq α] (hf : ∀ f, IsSubmodular f → IsSubmodular (G f))
    {d : ℕ} (hd : Fintype.card ι ≤ 2^d)
include hf hd

theorem Journal.child_paid (z : ℕ × Bool) :
    Compiles h (3*d) (discrete α (Mark ι)) (child r k G z) := by
  let v (i : ι) : Goal α (Mark ι) := fun _ g => g (some (i,z.2))
  have hv (i) : Compiles h 0 (discrete α (Mark ι)) (v i) := Compiles.fixed _ _ _
  have hz := Compiles.fixed h 0 (none : Mark ι)
  have hn : ∀ f, IsSubmodular f → ∀ i, 0 ≤ weight r k G z i f :=
    fun f hi => weight_nonneg r k G (hf f hi) z
  have h0 : Measured h (fun f => ∑ i ∈ (∅ : Finset ι), weight r k G z i f) := by
    simpa only [sum_empty] using Measured.zero h
  have he := Bisect.compile r hn hv hz (j.reader z) d
    (fun _ hi => (notMem_empty _ hi).elim)
    (fun _ _ _ _ => mem_univ _) (empty_subset _) h0 (j.budget_measured z)
    (by simpa using hd)
  simp only [Nat.zero_add, sdiff_empty, Nat.mul_comm d 3] at he
  exact he

theorem Journal.compile : Compiles h (3*d) (discrete α (Mark ι)) (draw r k G) :=
  Choice.compile (fun z _ => j.budget_measured z)
    (fun f hsub z _ => budget_nonneg r k G (hf f hsub) z)
    (fun z _ => j.child_paid hf hd z) (Compiles.fixed _ _ _)

theorem Journal.exact {f : Table α} (hsub : IsSubmodular f) (i : ι) :
    draw r k G f (Bucket.value (cap r k G f) i) =
      greedyOn r (G f) univ i - greedyOn (CountSort.sorted r k) (G f) univ i :=
  exact_value r k G (hf f hsub) (realized (j.compile hf hd) hsub) i

end
end SFM.PriceTransport.CountMotion
