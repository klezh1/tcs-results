module

public import SFM.RestrictionAuditIncumbent
import Mathlib.Data.Finset.Sort

/-!
# Local probes at the original physical prefixes

For a set of live labels, the local ground set is its subtype. A fixed
prefix is included before expanding to original elements. We check both
the low-slab predicate used by the filter and the internal sign base
computed by the paid oracle plan. The local rank uses the restriction
of the global tie rule.
-/

@[expose] public section
namespace SFM.RestrictionAudit

open Finset Kernels Transfer Slab SignBase FiniteMenu
open scoped Classical
noncomputable section

variable {α β γ : Type}

def slice (P C : Finset β) : Labels β C := fromGroups P (fun i : C => {i.val})

section Addresses
variable [Fintype β] [DecidableEq β]

theorem expand_slice (P C : Finset β) (S : Finset C) :
    expand (slice P C) S = P ∪ S.map (inclusion C) := by
  unfold slice
  rw [expand_groups]
  · congr 1
    ext i
    simp [mem_map, Slab.inclusion]
  · intro i j hij
    exact disjoint_singleton.mpr (fun he => hij (Subtype.ext he))

theorem on_slice (P C : Finset β) (f : Finset β → ℝ) :
    table (slice P C) f = minor (inclusion C) f P := by
  funext S
  simp [table, expand_slice, minor]

omit [Fintype β] in
theorem represented {C S : Finset β} (h : S ⊆ C) :
    ∃ T : Finset C, T.map (inclusion C) = S := by
  refine ⟨S.subtype (· ∈ C), ?_⟩
  ext i
  constructor
  · intro hi
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
    exact mem_subtype.mp hj
  · intro hi
    exact mem_map.mpr ⟨⟨i, h hi⟩, mem_subtype.mpr hi, rfl⟩

variable [Fintype α] (ρ : Labels α β)

theorem slice_value (P C : Finset β) (f : Finset α → ℝ) :
    minValue (f ∘ expand (compose ρ (slice P C))) =
      lower (fun U => f (expand ρ (P ∪ U))) C := by
  apply le_antisymm
  · obtain ⟨U, hu, he⟩ := exists_lower (fun U => f (expand ρ (P ∪ U))) C
    obtain ⟨T, rfl⟩ := represented hu
    rw [he]
    simpa only [Function.comp_apply, expand_compose, expand_slice] using
      minValue_le (f ∘ expand (compose ρ (slice P C))) T
  · obtain ⟨T, he⟩ := exists_minValue (f ∘ expand (compose ρ (slice P C)))
    rw [he, Function.comp_apply, expand_compose, expand_slice]
    exact lower_le (fun U => f (expand ρ (P ∪ U))) (map_inclusion_subset _ _)

theorem slice_improves (P C : Finset β) (f : Finset α → ℝ) (Z : Finset α) :
    minValue (f ∘ expand (compose ρ (slice P C))) < f Z ↔
      ∃ U ⊆ C, f (expand ρ (P ∪ U)) < f Z := by
  rw [slice_value]
  constructor
  · intro h
    obtain ⟨U, hu, he⟩ := exists_lower (fun U => f (expand ρ (P ∪ U))) C
    exact ⟨U, hu, he ▸ h⟩
  · rintro ⟨U, hu, he⟩
    exact lt_of_le_of_lt (lower_le (fun W => f (expand ρ (P ∪ W))) hu) he

end Addresses

section Order
variable [Fintype β] [DecidableEq β] [LinearOrder γ]

theorem local_rank (r : β ↪ γ) :
    ∃ p : Centerpoint.Ranking β, ∀ h, canonical p.toEmbedding h = canonical r h := by
  let J := univ.map r
  have hc : J.card = Fintype.card β := (card_map r).trans card_univ
  let e := (J.orderIsoOfFin hc).symm
  let b : β → J := fun i => ⟨r i, mem_map_of_mem r (mem_univ i)⟩
  have hb : Function.Bijective b := by
    rw [Fintype.bijective_iff_injective_and_card, Fintype.card_coe]
    exact ⟨fun _ _ h => r.injective (congrArg Subtype.val h), hc.symm⟩
  let p := (Equiv.ofBijective b hb).trans e.toEquiv
  have hp (i j : β) : p.toEmbedding i < p.toEmbedding j ↔ r i < r j :=
    e.lt_iff_lt (x := b i) (y := b j)
  refine ⟨p, fun h => ?_⟩
  funext i
  have he : (univ.filter fun j => p.toEmbedding j < p.toEmbedding i) =
      (univ.filter fun j => r j < r i) := by
    ext j
    simp only [mem_filter, hp]
  simp only [canonical, greedyOn, he]

end Order

section Plans
variable {Q A Y Z B : Type} {d : ℕ}

def mapLeaves (g : Y → Z) : {d : ℕ} → Plan Q A Y d → Plan Q A Z d
  | _, .output y => .output (g y)
  | _, .query q k => .query q (fun v => mapLeaves g (k v))

theorem finish_map (obs : B → List Q → A) (x : B) (h : List Q)
    (g : Y → Z) (p : Plan Q A Y d) :
    let a := SignOracle.finish obs x h p
    SignOracle.finish obs x h (mapLeaves g p) = (a.1, g a.2) := by
  induction p generalizing h with
  | output => rfl
  | query q k ih => exact ih _ _

end Plans

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [LinearOrder γ] (ρ : Labels α β) (r : β ↪ γ) {F : Finset (Form (Finset α))}

/-- Pay for the actual prefix even if it has never been queried. The
output is a tuple of finite-menu indices, all supported by the final history. -/
theorem atom_prices (P C : Finset β) (hf : Local.family α ↥C ⊆ F) :
    ∃ t : Local.Tree F (↥C → ↥F) (SignOracle.budget C.card + 1),
      ∀ (f : Finset α → ℝ) (h : List (Finset α)), IsSubmodular f →
        let z := SignOracle.finish (observe F) f h t
        ∀ i : C, (z.2 i).val.Supported z.1 ∧
          (z.2 i).val.eval f = atomBase r (table ρ f) P C i := by
  obtain ⟨p, hp⟩ := local_rank ((inclusion C).trans r)
  let ψ := compose ρ (slice P C)
  obtain ⟨t, ht⟩ := Local.sign_plan hf ψ p
  let label (w : SignOracle.Witnesses C) (i : C) : F :=
    ⟨_, Local.physical_mem hf ψ p w i⟩
  rw [← Fintype.card_coe]
  refine ⟨.query (expand ψ ∅) (fun _ => mapLeaves label t), ?_⟩
  intro f h hsub
  rw [SignOracle.finish, finish_map]
  dsimp only
  intro i
  obtain ⟨_, hs, he⟩ := ht f (expand ψ ∅ :: h) hsub List.mem_cons_self i
  refine ⟨hs, he.trans ?_⟩
  rw [hp, atomBase, show table ψ f = _ from compose_table ρ (slice P C) f, on_slice]

variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
  (D : Layout β ι σ)

/-- The same bit used by a local minimum probe decides membership in
the visit's low set, using the incumbent from before the probe. -/
theorem slab_bit (s : σ) (hf : Local.family α ↥(D.region s) ⊆ F) (Z : Finset α) :
    ∃ t : Local.Tree F (Finset α × Bool)
        (((D.region s).card + 1) * ((D.region s).card ^ 2 + 1) + 1),
      ∀ (f : Finset α → ℝ) (h : List (Finset α)) (X : Finset β) (L : σ → ℝ)
        (a : Readings D ρ f X Z L h),
        let z := SignOracle.finish (observe F) f h t
        z.2.1 ∈ z.1 ∧ (z.2.2 = true ↔ s ∈ (a.visit r).low) := by
  let ψ := compose ρ (slice (D.start s) (D.region s))
  obtain ⟨t, ht⟩ := Local.slab_test hf ψ Z
  rw [← Fintype.card_coe]
  refine ⟨t, fun f h X L a => ?_⟩
  obtain ⟨hp, _, hb⟩ := ht f h a.legal a.known
  exact ⟨hp, hb.trans ((slice_improves ρ _ _ f Z).trans (a.low_iff r s).symm)⟩

end
end SFM.RestrictionAudit
