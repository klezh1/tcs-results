module

public import SFM.SlabLocalPrice
public import SFM.FiniteMenuOffsets
public import SFM.FiniteMenuMass

/-!
# Constrained residual minima on individual labels

Each virtual call reads a single physical address. Its offset and all
canonical prices are supported before the call. Querying the final
attaining address supplies a symbolic fee for comparison with other
pairs, even when the minimization plan did not need its actual value.
-/

@[expose] public section
namespace SFM.SlabLocal

open Finset Kernels Transfer FiniteMenu Slab Widths
open scoped Classical
noncomputable section

variable {Q O α ι σ β : Type} [Fintype α] [Fintype ι]
  [DecidableEq α] [DecidableEq ι] [LinearOrder β]
  {D : Layout α ι σ} {r : α ↪ β}

def pin (i j : α) (S : Finset α) := insert i (S.erase j)

omit [Fintype α] in
theorem pin_submodular {f : Finset α → ℝ} (hf : IsSubmodular f) (i j : α) :
    IsSubmodular (f ∘ pin i j) := by
  intro A B
  have hu : pin i j (A ∪ B) = pin i j A ∪ pin i j B := by
    ext x; simp only [pin, mem_insert, mem_erase, mem_union]; tauto
  have ht : pin i j (A ∩ B) = pin i j A ∩ pin i j B := by
    ext x; simp only [pin, mem_insert, mem_erase, mem_inter]; tauto
  simp only [Function.comp_apply, hu, ht]
  exact hf _ _

theorem pin_value {f : Finset α → ℝ} {i j : α} (hne : i ≠ j)
    {X : Finset α} (hx : IsMinimizer (f ∘ pin i j) X) :
    f (pin i j X) = f (pairCut f i j) := by
  obtain ⟨⟨hi,hj⟩, hp⟩ := pairCut_spec f hne
  refine le_antisymm ?_ (hp _ (mem_insert_self _ _) (by simp [pin, Ne.symm hne]))
  have h := hx (pairCut f i j)
  simpa only [Function.comp_apply, pin, erase_eq_of_notMem hj, insert_eq_of_mem hi] using h

variable (φ : Finset α → Q) (s : σ)

def location (D : Layout α ι σ) (s : σ) (W : Finset (D.region s)) :=
  φ (D.start s ∪ W.map (inclusion (D.region s)))

def charges (D : Layout α ι σ) (s : σ) (c : D.region s → Price Q)
    (W : Finset (D.region s)) :=
  (entry (φ (D.start s))).combine (totalForm (amount ∘ c) W) 1 1

def score (D : Layout α ι σ) (s : σ) (c : D.region s → Price Q)
    (W : Finset (D.region s)) :=
  (entry (location φ D s W)).combine (charges φ D s c W) 1 (-1)

variable [Fintype Q] {s : σ} {φ : Finset α → Q} {h : List Q}
  {v : Visit D r} {a : Q → ℝ} {c : D.region s → Price Q}

theorem charges_paid (h₀ : φ (D.start s) ∈ h)
    (hc : ∀ i, PricePaid a h (c i) (v.b i)) (W : Finset (D.region s)) :
    (charges φ D s c W).Supported h :=
  Form.combine_supported (entry_supported h₀) (total_supported (f := amount ∘ c)
    (fun i => (hc i).1) W) _ _

theorem score_value (ha : Realizes φ a v) (hc : ∀ i, PricePaid a h (c i) (v.b i))
    (W : Finset (D.region s)) :
    a (location φ D s W) - (charges φ D s c W).eval a = table v s W := by
  have ht := tight v (start_initial D s)
  rw [Widths.residual, sub_eq_zero] at ht
  rw [table, SignBase.minor, tight v (start_initial D s), sub_zero, Widths.residual,
    sum_union ((start_disjoint D s).mono_right (map_inclusion_subset _ _)), ← ht, sum_map,
    ha _, ha _, charges, Form.eval_combine, eval_entry, eval_total, Rat.cast_one,
    one_mul, one_mul, location]
  have he : (∑ i ∈ W, ((amount ∘ c) i).eval a) =
      ∑ i ∈ W, v.b (inclusion (D.region s) i) :=
    sum_congr rfl fun i _ => (hc i).2
  rw [he]
  ring

variable (x : O → Q → ℝ) (φ : Finset α → Q) (V : O → Visit D r) (s : σ)
  (c : D.region s → Price Q)

/-- A compiled minimum on the local ground set is valid for every row,
including a row whose hidden prices tie at several minimizing sets. -/
theorem measure_pair (e : pairs D s) :
    CanRead x (calls (D.region s).card)
      (fun o h => Realizes φ (x o) (V o) ∧ ∀ i, PricePaid (x o) h (c i) ((V o).b i))
      (fun o h W => (score φ D s c W).Supported h ∧
        (score φ D s c W).eval (x o) = directed (V o) s e) := by
  let π := pin e.val.1 e.val.2
  let b := location φ D s ∘ π
  let g := charges φ D s c ∘ π
  obtain ⟨L, hL⟩ := corrected_minimum b g
  refine ⟨L, fun F hF => ?_⟩
  obtain ⟨p, hp⟩ := hL F hF
  let q := φ (D.start s)
  rw [calls, ← Fintype.card_coe (D.region s)]
  refine ⟨.query q (fun _ => appendQuery b (fun X _ => π X) p), fun o l ho => ?_⟩
  let u := SignOracle.finish (observe F) (x o) (q :: l) p
  have hl (i : D.region s) : PricePaid (x o) (q :: l) (c i) ((V o).b i) :=
    ⟨support_mono (ho.2 i).1 (fun _ he => List.mem_cons_of_mem _ he), (ho.2 i).2⟩
  have hs (X) : (g X).Supported (q :: l) :=
    charges_paid (φ := φ) List.mem_cons_self hl _
  have he : (fun X => x o (b X) - (g X).eval (x o)) = table (V o) s ∘ π :=
    funext fun X => score_value ho.1 (h := l) ho.2 (π X)
  have hmin := hp (x o) (q :: l) hs
  rw [he] at hmin
  have hval := pin_value (pairs_ne e.property) (hmin (pin_submodular (table_submodular _ _) _ _))
  dsimp only
  rw [SignOracle.finish, finish_append]
  dsimp only
  constructor
  · apply Form.combine_supported (entry_supported List.mem_cons_self)
    exact support_mono (hs u.2) fun t ht =>
      List.mem_cons_of_mem _ (finish_contains (observe F) (x o) (q :: l) p t ht)
  · rw [score, Form.eval_combine, eval_entry, Rat.cast_neg, Rat.cast_one, one_mul,
      neg_one_mul, ← sub_eq_add_neg, score_value ho.1 (h := l) ho.2]
    exact hval

theorem measure_pairs :
    CanRead x ((pairs D s).card * calls (D.region s).card)
      (fun o h => Realizes φ (x o) (V o) ∧ ∀ i, PricePaid (x o) h (c i) ((V o).b i))
      (fun o h (W : ↥(pairs D s) → Finset (D.region s)) => ∀ e,
        (score φ D s c (W e)).Supported h ∧
        (score φ D s c (W e)).eval (x o) = directed (V o) s e) := by
  have hp := CanRead.tabulate (x := x) (I := ↥(pairs D s)) (Y := Finset (D.region s))
    (pre := fun o h => Realizes φ (x o) (V o) ∧ ∀ i, PricePaid (x o) h (c i) ((V o).b i))
    (fun e o h W => (score φ D s c W).Supported h ∧
      (score φ D s c W).eval (x o) = directed (V o) s e)
    (fun _ _ _ he hp => ⟨hp.1, fun i => ⟨support_mono (hp.2 i).1 he, (hp.2 i).2⟩⟩)
    (fun _ _ _ _ _ he hp => ⟨support_mono hp.1 he, hp.2⟩)
    (measure_pair x φ V s c)
  rw [Fintype.card_coe] at hp
  exact hp

end
end SFM.SlabLocal
