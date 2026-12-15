module

public import SFM.SlabReference

/-!
# The slab residual on a reference order

Subtract the lifted sign base on the full ground set. Its residual
vanishes on both prefixes of every slab. Submodularity at those prefixes
allows the residuals of all disjoint slabs to be charged once to the slack
of the original set, even when that set splits atoms.
-/

@[expose] public section
namespace SFM.SlabLocal
open Finset Interleave Slab Widths
noncomputable section

variable {α ι σ β : Type*} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
  [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β}

/-- The two arguments at the ends of the slab are whole-atom prefixes. -/
def stop (D : Layout α ι σ) (s : σ) := D.start s ∪ D.region s

def Initial (D : Layout α ι σ) (P : Finset α) : Prop :=
  ∃ u : List ι, u <+: D.order ∧ P = cover D.A u

theorem start_initial (D : Layout α ι σ) (s : σ) : Initial D (D.start s) := by
  obtain ⟨a, c, he, hs⟩ := D.interval s
  exact ⟨a, ⟨_, he.symm⟩, hs⟩

theorem stop_initial (D : Layout α ι σ) (s : σ) : Initial D (stop D s) := by
  obtain ⟨a, c, he, hs⟩ := D.interval s
  exact ⟨a ++ D.atoms s, ⟨c, by rw [List.append_assoc, ← he]⟩,
    by rw [stop, hs, cover_append]; rfl⟩

theorem Initial.chain {P Q : Finset α} (hP : Initial D P) (hQ : Initial D Q) :
    P ⊆ Q ∨ Q ⊆ P := by
  obtain ⟨u, hu, rfl⟩ := hP
  obtain ⟨v, hv, rfl⟩ := hQ
  rcases List.prefix_or_prefix_of_prefix hu hv with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · left; rw [cover_append]; exact subset_union_left
  · right; rw [cover_append]; exact subset_union_left

theorem start_disjoint (D : Layout α ι σ) (s : σ) : Disjoint (D.start s) (D.region s) := by
  obtain ⟨a, c, he, hs⟩ := D.interval s
  have hd := D.disjoint
  rw [he, List.pairwise_append] at hd
  rw [hs, Layout.region]
  exact disjoint_cover D.A (fun i hi j hj => hd.2.2 i hi j (List.mem_append.mpr (.inl hj)))

theorem earlier {s t : σ} (hne : t ≠ s) (hn : (D.region s).Nonempty)
    (h : (D.start t).card ≤ (D.start s).card) : D.region t ⊆ D.start s := by
  have hs : D.start t ⊆ D.start s := by
    rcases (start_initial D t).chain (start_initial D s) with h' | h'
    · exact h'
    · exact (eq_of_subset_of_card_le h' h).symm.subset
  have hd := D.separate t s hne
  rcases (stop_initial D t).chain (stop_initial D s) with h' | h'
  · intro x hx
    exact (mem_union.mp (h' (mem_union_right _ hx))).resolve_right (disjoint_left.mp hd hx)
  · obtain ⟨x, hx⟩ := hn
    rcases mem_union.mp (h' (mem_union_right _ hx)) with hxt | hxt
    · exact False.elim (disjoint_left.mp (start_disjoint D s) (hs hxt) hx)
    · exact False.elim (disjoint_left.mp hd hxt hx)

variable (v : Visit D r)

theorem tight {P : Finset α} (hp : Initial D P) : Widths.residual v.f v.b P = 0 := by
  obtain ⟨u, ⟨l, hu⟩, rfl⟩ := hp
  have hd := D.disjoint
  have hb := v.lift
  rw [← hu, List.pairwise_append] at hd
  rw [← hu, lift_append] at hb
  rw [Widths.residual, lift_total D.A r v.submodular hd.1 hb.1, empty_union, v.normalized, sub_zero,
    sub_self]

/-- Residual of the selected parts of the slab in its actual minor. -/
def cost (s : σ) (X : Finset α) := Widths.residual v.f v.b (D.start s ∪ (X ∩ D.region s))

theorem cost_nonneg (s : σ) (X : Finset α) : 0 ≤ cost v s X :=
  residual_nonneg v.base _

theorem cost_eq {S : Finset α} {s : σ} (hs : S ⊆ D.region s) :
    cost v s S = v.f (D.start s ∪ S) - v.f (D.start s) - ∑ x ∈ S, v.b x := by
  have h := tight v (start_initial D s)
  rw [Widths.residual, sub_eq_zero] at h
  rw [cost, inter_eq_left.mpr hs, Widths.residual, sum_union ((start_disjoint D s).mono_right hs),
    ← h, sub_add_eq_sub_sub]

theorem cost_step (s : σ) (X : Finset α) :
    cost v s X + Widths.residual v.f v.b (X ∩ D.start s) ≤ Widths.residual v.f v.b X := by
  have h := submodular_residual v.submodular v.b
  have h₁ := h (D.start s) X
  have h₂ := h (D.start s ∪ X) (stop D s)
  rw [tight v (start_initial D s), inter_comm] at h₁
  rw [tight v (stop_initial D s), stop, ← union_inter_distrib_left] at h₂
  unfold cost
  linarith only [h₁, h₂, residual_nonneg v.base ((D.start s ∪ X) ∪ (D.start s ∪ D.region s))]

theorem costs_le (A : Finset σ) (X : Finset α) :
    ∑ s ∈ A, cost v s X ≤ Widths.residual v.f v.b X := by
  classical
  induction A using Finset.induction_on_max_value (fun s => (D.start s).card) generalizing X with
  | empty => rw [sum_empty]; exact residual_nonneg v.base _
  | insert s A hs hmax ih =>
    rw [sum_insert hs]
    rcases (D.region s).eq_empty_or_nonempty with h | h
    · rw [cost, h, inter_empty, union_empty, tight v (start_initial D s), zero_add]
      exact ih X
    · refine le_trans (add_le_add le_rfl ?_) (cost_step v s X)
      refine le_trans (le_of_eq ?_) (ih (X ∩ D.start s))
      refine sum_congr rfl fun t ht => ?_
      have hr := earlier (D := D) (show t ≠ s from fun e => hs (e ▸ ht)) h (hmax t ht)
      rw [cost, cost, inter_assoc, inter_eq_right.mpr hr]

theorem sum_le_slack [Fintype σ] :
    ∑ s, cost v s v.X ≤ v.slack := costs_le v univ v.X

end
end SFM.SlabLocal
