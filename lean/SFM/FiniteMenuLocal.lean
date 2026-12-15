module

public import SFM.FiniteMenuProject
public import SFM.RestrictionAudit

/-!
# Projected minimum tests and internal prices on the original table

An arbitrary labeling of original elements by pins or local coordinates
defines an address map. The affine list is fixed before choosing the map.
The one-slab test includes the final witness query and compares its value
against the earlier incumbent. The price computation uses an already paid
offset and returns symbolic prices supported by the physical query history.
-/

@[expose] public section
namespace SFM.FiniteMenu

open Finset Kernels Transfer
open scoped Classical
noncomputable section

variable {Q A Y Z : Type} {d : ℕ}

/-- One final query chosen from the output of a deterministic subroutine. -/
def appendQuery (q : Y → Q) (out : Y → A → Z) :
    {d : ℕ} → Plan Q A Y d → Plan Q A Z (d+1)
  | _, .output y => .query (q y) fun v => .output (out y v)
  | _, .query r next => .query r fun v => appendQuery q out (next v)

theorem finish_append {B : Type} (obs : B → List Q → A) (x : B) (h : List Q)
    (q : Y → Q) (out : Y → A → Z) (t : Plan Q A Y d) :
    let a := SignOracle.finish obs x h t
    SignOracle.finish obs x h (appendQuery q out t) =
      (q a.2 :: a.1, out a.2 (obs x (q a.2 :: a.1))) := by
  induction t generalizing h with
  | output => rfl
  | query r next ih => exact ih _ _

theorem finish_contains {B : Type} (obs : B → List Q → A) (x : B) (h : List Q)
    (t : Plan Q A Y d) : ∀ q ∈ h, q ∈ (SignOracle.finish obs x h t).1 := by
  induction t generalizing h with
  | output => exact fun _ hq => hq
  | query r next ih => exact fun q hq => ih _ _ q (List.mem_cons_of_mem _ hq)

def difference (p q : Q) := (entry p).combine (entry q) 1 (-1)

theorem difference_supported {p q : Q} {h : List Q} (hp : p ∈ h) (hq : q ∈ h) :
    (difference p q).Supported h :=
  Form.combine_supported (entry_supported hp) (entry_supported hq) _ _

@[simp] theorem eval_difference [Fintype Q] (p q : Q) (x : Q → ℝ) :
    (difference p q).eval x = x p - x q := by
  simp [difference, Form.eval_combine, sub_eq_add_neg]

def differences (Q : Type) [Fintype Q] :=
  listForms fun z : Q × Q => difference z.1 z.2

theorem difference_mem [Fintype Q] (p q : Q) : difference p q ∈ differences Q :=
  mem_image.mpr ⟨(p,q), mem_univ _, rfl⟩

/-- A strict improvement, with an equal value leaving the incumbent unchanged. -/
def better [Fintype Q] {F : Finset (Form Q)} (hd : differences Q ⊆ F) (p q : Q)
    (v : Menu.Signs ↥F) := !(v ⟨_, hd (difference_mem p q)⟩).1

theorem better_iff [Fintype Q] {F : Finset (Form Q)} (hd : differences Q ⊆ F)
    {p q : Q} {h : List Q} (hp : p ∈ h) (hq : q ∈ h) (x : Q → ℝ) :
    better hd p q (observe F x h) = true ↔ x p < x q := by
  simp only [better, observe_form (hd (difference_mem p q)) (difference_supported hp hq),
    eval_difference, Bool.not_eq_true', decide_eq_false_iff_not, not_le, sub_neg]

namespace Local

open RestrictionAudit

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {F : Finset (Form (Finset α))}

/-- Symbolic price on the small table. -/
def price (r : Centerpoint.Ranking β) (W : SignOracle.Witnesses β) (i : β) :
    Form (Finset β) := ⟨0, fun T => (SignOracle.priceCoeff r W i T : ℚ)⟩

theorem price_supported {r : Centerpoint.Ranking β} {W : SignOracle.Witnesses β}
    {x : Finset β → ℝ} {h : List (Finset β)} (hc : SignOracle.Complete r x h W) (i : β) :
    (price r W i).Supported h := by
  intro T ht
  have hz := not_not.mp (mt (hc.support i T) ht)
  simp [price, hz]

theorem eval_price {r : Centerpoint.Ranking β} {W : SignOracle.Witnesses β}
    {x : Finset β → ℝ} {h : List (Finset β)} (hc : SignOracle.Complete r x h W) (i : β) :
    (price r W i).eval x = SignBase.canonical r.toEmbedding x i := by
  rw [← hc.evaluate_eq, Form.eval, SignOracle.evaluate]
  have hs := price_supported hc i
  rw [← sum_subset (subset_univ h.toFinset) (f := fun T =>
    ((price r W i).coeff T : ℝ) * x T) (by
      intro T _ ht
      rw [hs T (by simpa using ht), Rat.cast_zero, zero_mul])]
  simp [price]

local instance signFintype (β : Type) [Fintype β] : Fintype (SignMenu.Index β) :=
  Fintype.ofFinite _

local instance witnessFintype (β : Type) [Fintype β] :
    Fintype (Centerpoint.Ranking β × SignOracle.Witnesses β × β) :=
  Fintype.ofFinite _

/-- Include all branches, masks, rankings and constrained minimum witnesses. -/
def small (β : Type) [Fintype β] [DecidableEq β] : Finset (Form (Finset β)) :=
  forms (SignMenu.menu β) ∪
    listForms fun v : Centerpoint.Ranking β × SignOracle.Witnesses β × β =>
      price v.1 v.2.1 v.2.2

/-- One list for all restrictions of this fixed dimension. -/
def family (α β : Type) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] :
    Finset (Form (Finset α)) :=
  differences (Finset α) ∪ projections (Finset α) (small β)

theorem projected (hf : family α β ⊆ F) (φ : Finset β → Finset α) (o : Option (Finset α)) :
    Projected (SignMenu.menu β) φ o F := by
  apply Projected.of_subset
  intro a ha
  obtain ⟨⟨ψ,q,b⟩,_,rfl⟩ := mem_image.mp ha
  exact hf (mem_union_right _ (project_mem (mem_union_left _ b.property) ψ q))

theorem prices (hf : family α β ⊆ F) (φ : Finset β → Finset α) (o : Option (Finset α))
    (r : Centerpoint.Ranking β) (W : SignOracle.Witnesses β) (i : β) :
    project φ o (price r W i) ∈ F := by
  apply hf
  apply mem_union_right
  apply project_mem
  exact mem_union_right _ (mem_image.mpr ⟨(r,W,i), mem_univ _, rfl⟩)

abbrev Tree (F : Finset (Form (Finset α))) (Y : Type) :=
  Plan (Finset α) (Menu.Signs ↥F) Y

/-- The cubic local plan does not assume any purchases outside of its
own calls. The local table uses raw values so no offset query is needed. -/
theorem minimum_plan (hf : family α β ⊆ F) (ρ : Labels α β) :
    ∃ t : Tree F (Finset β) ((Fintype.card β + 1) * (Fintype.card β ^ 2 + 1)),
      ∀ (f : Finset α → ℝ) (h : List (Finset α)), IsSubmodular f →
        IsMinimizer (f ∘ RestrictionAudit.expand ρ) (run (observe F) f h t) := by
  obtain ⟨p,hp⟩ := SignMenu.cubic_plan β
  let e := projected hf (RestrictionAudit.expand ρ) none
  refine ⟨e.plan [] p, fun f h hsub => ?_⟩
  obtain ⟨_,_,_,hy⟩ := e.plan_finish (k := []) (h := h) f (by simp) offset_free p
  rw [SignOracle.finish_run, SignOracle.finish_run, local_none] at hy
  rw [hy]
  exact hp _ (raw_submodular ρ hsub)

/-- End the slab test with a real call at an attaining address. The output
bit records improvement over the incumbent from before the test. -/
theorem slab_test (hf : family α β ⊆ F) (ρ : Labels α β) (U : Finset α) :
    ∃ t : Tree F (Finset α × Bool) ((Fintype.card β + 1) * (Fintype.card β ^ 2 + 1) + 1),
      ∀ (f : Finset α → ℝ) (h : List (Finset α)), IsSubmodular f → U ∈ h →
        let z := SignOracle.finish (observe F) f h t
        z.2.1 ∈ z.1 ∧ f z.2.1 = SignBase.minValue (f ∘ RestrictionAudit.expand ρ) ∧
        (z.2.2 = true ↔ SignBase.minValue (f ∘ RestrictionAudit.expand ρ) < f U) := by
  obtain ⟨p,hp⟩ := minimum_plan hf ρ
  have hd : differences (Finset α) ⊆ F := fun _ ha => hf (mem_union_left _ ha)
  let φ := RestrictionAudit.expand ρ
  refine ⟨appendQuery φ (fun s v => (φ s, better hd (φ s) U v)) p, fun f h hsub hU => ?_⟩
  have hu := finish_contains (observe F) f h p U hU
  have hmin := SignBase.minValue_eq (hp f h hsub)
  rw [← SignOracle.finish_run] at hmin
  rw [finish_append]
  refine ⟨List.mem_cons_self, hmin.symm, ?_⟩
  rw [better_iff hd List.mem_cons_self (List.mem_cons_of_mem _ hu), hmin]
  rfl

/-- A canonical coordinate on the normalized restriction as a single
affine expression in the purchased physical values. -/
def physical (ρ : Labels α β) (r : Centerpoint.Ranking β) (W : SignOracle.Witnesses β)
    (i : β) : Form (Finset α) :=
  project (RestrictionAudit.expand ρ) (some (RestrictionAudit.expand ρ ∅)) (price r W i)

theorem physical_mem (hf : family α β ⊆ F) (ρ : Labels α β) (r : Centerpoint.Ranking β)
    (W : SignOracle.Witnesses β) (i : β) : physical ρ r W i ∈ F :=
  prices hf _ _ _ _ _

omit [DecidableEq α] [Fintype β] [DecidableEq β] in
theorem table_eq (ρ : Labels α β) (f : Finset α → ℝ) :
    localTable (RestrictionAudit.expand ρ) (some (RestrictionAudit.expand ρ ∅)) f =
      table ρ f := by
  funext s
  rw [local_some, table]

/-- Only the offset has to be in the initial public record. In addition
to the exact mathematical base, each output coordinate supplies a sign
and a ratio argument in the same finite list. -/
theorem sign_plan (hf : family α β ⊆ F) (ρ : Labels α β) (r : Centerpoint.Ranking β) :
    ∃ p : Tree F (SignOracle.Witnesses β) (SignOracle.budget (Fintype.card β)),
      ∀ (f : Finset α → ℝ) (h : List (Finset α)), IsSubmodular f →
        RestrictionAudit.expand ρ ∅ ∈ h →
        let z := SignOracle.finish (observe F) f h p
        ∀ i, physical ρ r z.2 i ∈ F ∧ (physical ρ r z.2 i).Supported z.1 ∧
          (physical ρ r z.2 i).eval f = SignBase.canonical r.toEmbedding (table ρ f) i := by
  obtain ⟨p,hp⟩ := SignMenu.quartic_plan r
  let e := projected hf (RestrictionAudit.expand ρ) (some (RestrictionAudit.expand ρ ∅))
  refine ⟨e.plan [] p, fun f h hsub hQ => ?_⟩
  obtain ⟨l,hk,hh,hw⟩ := e.plan_finish (k := []) f (by simp) (offset_paid hQ) p
  rw [table_eq, List.append_nil] at hk
  rw [table_eq] at hw
  have hc := hp _ (submodular ρ hsub)
  change SignOracle.Complete r (table ρ f)
    (SignOracle.finish SignMenu.observe (table ρ f) [] p).1
    (SignOracle.finish SignMenu.observe (table ρ f) [] p).2 at hc
  change (SignOracle.finish SignMenu.observe (table ρ f) [] p).1 = l at hk
  rw [hk] at hc
  dsimp only
  intro i
  refine ⟨physical_mem hf _ _ _ _, ?_, ?_⟩
  · rw [hw, hh]
    exact project_supported (price_supported hc i)
      (fun s hs => List.mem_append_left _ (List.mem_map_of_mem hs))
      (offset_paid (List.mem_append_right _ hQ))
  · rw [hw, physical, eval_project, table_eq]
    exact eval_price hc i

end Local
end
end SFM.FiniteMenu
