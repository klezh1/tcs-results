module

public import SFM.MeasuredSampleAbsolute
public import SFM.PriceTransportInactive
public import SFM.PriceTransportTravel

/-!
# Active signatures at a mesh

All inactive labels share the dummy. A signature quotient on the fixed
type of representatives needs just one union query per value. Its greedy
prices are the projected prices of a stable collection of signatures.
Contracting the dummy excludes the entire inactive norm from the cap.
-/

@[expose] public section
namespace SFM.MeasuredSample.Mesh

open Finset SignBase Greedy CountSort PriceTransport.Travel
open scoped Classical
noncomputable section

variable {ι β δ : Type} [Fintype ι] [DecidableEq ι]
    [LinearOrder β] [LinearOrder δ]
    (r : ι → Option ι) {f : Table ι}

def fiber (S : Finset (Option ι)) := univ.filter fun i => r i ∈ S

def collapse (f : Table ι) : Table (Option ι) := fun S => f (fiber r S)

def active (f : Table ι) : Table (Option ι) := suffix {none} (collapse r f)

def address (S : Finset (Option ι)) := fiber r (insert none S)

@[simp] theorem fiber_mem (S : Finset (Option ι)) (i : ι) : i ∈ fiber r S ↔ r i ∈ S := by
  simp [fiber]

@[simp] theorem fiber_empty : fiber r ∅ = ∅ := by simp [fiber]

@[simp] theorem fiber_full : fiber r univ = univ := by simp [fiber]

@[simp] theorem fiber_compl (S : Finset (Option ι)) : fiber r Sᶜ = (fiber r S)ᶜ := by
  ext i
  simp only [fiber_mem, mem_compl]

theorem collapse_empty (he : f ∅ = 0) : collapse r f ∅ = 0 := by
  rw [collapse, fiber_empty, he]

theorem collapse_submodular (hf : IsSubmodular f) : IsSubmodular (collapse r f) := by
  intro S T
  have hu : fiber r (S ∪ T) = fiber r S ∪ fiber r T := by ext; simp
  have hi : fiber r (S ∩ T) = fiber r S ∩ fiber r T := by ext; simp
  unfold collapse
  rw [hu, hi]
  exact hf _ _

theorem active_address (f : Table ι) (S : Finset (Option ι)) :
    active r f S = f (address r S) - f (address r ∅) := by
  simp [active, suffix, collapse, address]

theorem active_submodular (hf : IsSubmodular f) : IsSubmodular (active r f) :=
  suffix_submodular _ (collapse_submodular r hf)

theorem active_empty (f : Table ι) : active r f ∅ = 0 := suffix_empty _ _

theorem sum_pushed (y : ι → ℝ) (S : Finset (Option ι)) :
    ∑ j ∈ S, pushed r y j = ∑ i ∈ fiber r S, y i := by
  unfold pushed fiber
  rw [sum_comm, sum_filter]
  exact sum_congr rfl fun i _ => by rw [sum_ite_eq]

theorem collapse_base {y : ι → ℝ} (hy : IsBase f y) : IsBase (collapse r f) (pushed r y) := by
  constructor
  · intro S
    rw [sum_pushed]
    exact hy.1 _
  · rw [sum_pushed, collapse, fiber_full]
    exact hy.2

omit [Fintype ι] [DecidableEq ι] in
def collect (t : Option ι ↪ δ) (s : ι ↪ β) : ι ↪ δ ×ₗ β :=
  ⟨fun i => toLex (t (r i), s i), fun _ _ h =>
    s.injective (congrArg Prod.snd (toLex.injective h))⟩

omit [Fintype ι] [DecidableEq ι] in
theorem earlier (t : Option ι ↪ δ) (s : ι ↪ β) {i j : ι}
    (h : collect r t s i < collect r t s j) : t (r i) ≤ t (r j) :=
  Prod.Lex.monotone_fst _ _ h.le

theorem collect_sum (t : Option ι ↪ δ) (s : ι ↪ β) (f : Table ι)
    (S : Finset (Option ι)) (hS : ∀ i ∈ S, ∀ j, t j ≤ t i → j ∈ S) :
    ∑ j ∈ S, pushed r (greedyOn (collect r t s) f univ) j = collapse r f S - f ∅ := by
  rw [sum_pushed]
  refine greedyOn_prefix _ _ ?_
  exact fun _ hi _ hj => (fiber_mem _ _ _).mpr
    (hS _ ((fiber_mem _ _ _).mp hi) _ (earlier r t s hj))

theorem collect_greedy (t : Option ι ↪ δ) (s : ι ↪ β) (f : Table ι) :
    greedyOn t (collapse r f) univ = pushed r (greedyOn (collect r t s) f univ) := by
  funext j
  have h₀ := collect_sum r t s f (prior t j) (by
    intro a ha b hb
    exact (mem_prior _ _ _).mpr (hb.trans_lt ((mem_prior _ _ _).mp ha)))
  have h₁ := collect_sum r t s f (insert j (prior t j)) (by
    intro a ha b hb
    rcases mem_insert.mp ha with rfl | ha
    · rcases hb.eq_or_lt with h | h
      · exact mem_insert.mpr (Or.inl (t.injective h))
      · exact mem_insert.mpr (Or.inr ((mem_prior _ _ _).mpr h))
    · exact mem_insert.mpr (Or.inr ((mem_prior _ _ _).mpr
        (hb.trans_lt ((mem_prior _ _ _).mp ha)))))
  rw [sum_insert (by simp : j ∉ prior t j), h₀] at h₁
  change collapse r f (insert j (prior t j)) - collapse r f (prior t j) = _
  linarith only [h₁]

def gathered (t : Option ι ↪ δ) (s : ι ↪ β) :=
  collect r (CountSort.promote t {none}) s

theorem gathered_price (t : Option ι ↪ δ) (s : ι ↪ β) (f : Table ι) (j : ι) :
    greedyOn t (active r f) univ (some j) = group r (greedyOn (gathered r t s) f univ) j := by
  rw [active, suffix_price, activePrice, ite_eq_right (by simp), collect_greedy r _ s]
  rfl

theorem active_cap (t : Option ι ↪ δ) (hf : IsSubmodular f) (he : f ∅ = 0)
    {y : ι → ℝ} (hy : IsBase f y) :
    Bucket.benchmark t (active r f) ≤ mass r y + 4 * Bucket.maxWidth (collapse r f) := by
  have h := suffix_cap {none} t (collapse_submodular r hf) (collapse_empty r he) (collapse_base r hy)
  have ha : (∑ j ∈ ({none} : Finset (Option ι))ᶜ, |pushed r y j|) = mass r y := by
    rw [show ({none} : Finset (Option ι))ᶜ = univ.filter (fun x => x ≠ none) by ext; simp,
      sum_filter, Fintype.sum_option]
    simp [mass, group]
  rwa [ha] at h

end
end SFM.MeasuredSample.Mesh
