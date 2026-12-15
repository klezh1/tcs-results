module

public import SFM.BaseFieldLedger
public import SFM.InternalPricePilotCost
public import SFM.InternalPricePilotRoute

/-!
# Executing the atomic paths of angular comparisons

Each pilot runs at its own actual prefix, independent of the activation
pattern in other windows. The scan identity of a ledger then telescopes
the internal price of every label. This remains true for a collection of
terminal comparisons even if they were installed in a different order.
-/

@[expose] public section
namespace SFM.BaseField
open Finset Interleave InternalPrice
noncomputable section

variable {α ι β : Type} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
  [LinearOrder β] {A : ι → Finset α} {P : Finset α} {u v : List ι}
  {D : ι → ι → ℝ} {d : ℝ} {K : ℕ} {I : Instruction α ι}
  {a : List (Instruction α ι)} {t : Instruction α ι → ℝ}

def Instruction.path (I : Instruction α ι) (A : ι → Finset α) (t : ℝ) :=
  PilotRoute.path A I.pre (I.pilot t) I.old I.newOrder

def paths (A : ι → Finset α) (t : Instruction α ι → ℝ) (a : List (Instruction α ι)) :=
  a.flatMap (fun I => I.path A (t I))

omit [DecidableEq ι] in
theorem Instruction.changes (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hv : I.Valid A D d) {c : ℝ} (ht : I.phase c)
    (hp : ∃ l, cover A l = I.pre) (r : α ↪ β) (f : Finset α → ℝ) (x : α) :
    ∑ k, visits (I.path A c) k * (PilotRoute.site A k).change r f x =
      I.diff A (fun Q i => onAtom r f Q (A i) x) := by
  obtain ⟨l,hl⟩ := hp
  have hr := PilotRoute.route A I.pre (I.pilot c) I.tile hv.1 I.perm (I.separates ht)
    I.stable ha hv.2.1 l [] hl
  have he := InternalPrice.telescope A r f hr x
  simp only [List.append_nil,coefficient,scan_append,empty_union,hl] at he
  exact he.trans (add_sub_add_left_eq_sub _ _ _)

theorem path_cost (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hd : 0 ≤ d) (hv : Usable A D d K a) (ht : ∀ I ∈ a, I.phase (t I))
    {f : Finset α → ℝ} (hf : IsSubmodular f) :
    routeCost (PilotRoute.site A) f (fun _ => d) (paths A t a) ≤ measuredBill A f t a := by
  induction a with
  | nil => simp [routeCost,paths,visits,measuredBill]
  | cons I a ih =>
    have hw := (hv I List.mem_cons_self).1
    have hr := PilotRoute.cost A I.pre (I.pilot (t I)) f d hw.1 I.perm ha hf hd
      (hw.2.2 _ (ht I List.mem_cons_self)).2
    have hu := ih (fun J hJ => hv J (List.mem_cons_of_mem _ hJ))
      (fun J hJ => ht J (List.mem_cons_of_mem _ hJ))
    rw [paths,List.flatMap_cons,routeCost_append,measuredBill,List.map_cons,List.sum_cons]
    exact add_le_add hr hu

omit [DecidableEq ι] in
theorem path_changes (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hv : Usable A D d K a) (ht : ∀ I ∈ a, I.phase (t I))
    (hp : ∀ I ∈ a, ∃ l, cover A l = I.pre) (r : α ↪ β) (f : Finset α → ℝ) (x : α) :
    ∑ k, visits (paths A t a) k * (PilotRoute.site A k).change r f x =
      (a.map fun I => I.diff A (fun Q i => onAtom r f Q (A i) x)).sum := by
  induction a with
  | nil => simp [paths,visits]
  | cons I a ih =>
    have hu := ih (fun J hJ => hv J (List.mem_cons_of_mem _ hJ))
      (fun J hJ => ht J (List.mem_cons_of_mem _ hJ))
      (fun J hJ => hp J (List.mem_cons_of_mem _ hJ))
    have hr := Instruction.changes ha (hv I List.mem_cons_self).1 (ht I List.mem_cons_self)
      (hp I List.mem_cons_self) r f x
    simp only [paths,List.flatMap_cons,visits_append,add_mul,sum_add_distrib,List.map_cons,
      List.sum_cons]
    exact congrArg₂ (· + ·) hr hu

omit [DecidableEq ι] in
theorem Ledger.changes (h : Ledger A P u v a) (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hv : Usable A D d K a) (ht : ∀ I ∈ a, I.phase (t I))
    (hp : ∃ l, cover A l = P) (r : α ↪ β) (f : Finset α → ℝ) (x : α) :
    ∑ k, visits (paths A t a) k * (PilotRoute.site A k).change r f x =
      scan A (fun Q i => onAtom r f Q (A i) x) P v -
      scan A (fun Q i => onAtom r f Q (A i) x) P u := by
  refine (path_changes ha hv ht ?_ r f x).trans (h.difference _)
  obtain ⟨l,hl⟩ := hp
  intro I hI
  obtain ⟨s,hs⟩ := h.prefixSet I hI
  exact ⟨l ++ s, by rw [cover_append,hl,hs]⟩

end
end SFM.BaseField
