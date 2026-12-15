module

public import SFM.SlabLocalTape
public import SFM.FiniteMenuGlobal

/-!
# Decoding the birth width forms from signs

The winning mask is selected using signs of differences of paid forms.
The width stored for later sampling is itself a form in the initial
measurement stock. Its coefficient four is produced by two doublings.
-/

@[expose] public section
namespace SFM.SlabLocal
open Finset Slab Kernels Competitor
open FiniteMenu
open scoped Classical
noncomputable section

variable {n : ℕ} {α ι σ : Type} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
  (ρ : RestrictionAudit.Labels (Fin n) α) (D : Layout α ι σ) (z : σ)
  (M : Global n)

def rectangle (Y : Finset α) : Form (Finset (Fin n)) :=
  MeasuredSample.rectangle (RestrictionAudit.expand ρ (D.start z))
    (RestrictionAudit.active ρ (side D z Y)) (RestrictionAudit.active ρ (side D z Yᶜ))

def twice {Q : Type} (u : Form Q) := u.combine u 1 1

def measure (Y : Finset α) := twice (twice (rectangle ρ D z Y))

theorem eval_measure (Y : Finset α) (f : Finset (Fin n) → ℝ) :
    (measure ρ D z Y).eval f = 4 * cutWidth (slabTable ρ D z f) Y := by
  simp only [measure,twice,rectangle,Form.eval_combine,Rat.cast_one,MeasuredSample.eval_rectangle,
    mask_width,RestrictionAudit.mass_table]
  ring

theorem rect_stock (Y : Finset α) : rectangle ρ D z Y ∈ M.seed := by
  have h : MeasuredSample.rectForms (Fin n) ⊆ M.seed :=
    fun _ ha => mem_union_right _ (mem_union_left _ (mem_union_left _
      (mem_union_left _ (mem_union_left _ ha))))
  exact MeasuredSample.rect_mem h _ _ _

theorem measure_stock (hn : 2 ≤ n) (Y : Finset α) :
    measure ρ D z Y ∈ M.measured := by
  have h := rect_stock ρ D z M Y
  have h₂ := mem_step h h M.one M.one
  exact expand_mono M.seed M.numbers (hn.trans M.ground_le) (mem_step h₂ h₂ M.one M.one)

theorem comparison_stock (hn : 2 ≤ n) (Y Z : Finset α) :
    minus (measure ρ D z Y) (measure ρ D z Z) ∈ M.target := by
  have hm := measure_stock ρ D z M hn
  exact M.aggregate_in (M.sums_in (subset_totals _ _
    (minus_mem (hm Y) (hm Z) M.one M.neg)))

def candidates (l : List (Finset α)) := insert ∅ l.toFinset

def sampleAddresses (l : List (Finset α)) :=
  (candidates l).image (address ρ D z) ∪ (candidates l).image (fun Y => address ρ D z Yᶜ)

theorem sample_count (l : List (Finset α)) :
    (sampleAddresses ρ D z l).card ≤ 2 * (l.length + 1) := by
  have h : (candidates l).card ≤ l.length + 1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (List.toFinset_card_le l) _)
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans h) (card_image_le.trans h))

theorem endpoints (l : List (Finset α)) :
    RestrictionAudit.expand ρ (D.start z) ∈ sampleAddresses ρ D z l ∧
    RestrictionAudit.expand ρ (D.start z ∪ D.region z) ∈ sampleAddresses ρ D z l := by
  have he : (∅ : Finset α) ∈ candidates l := mem_insert_self _ _
  rw [← lower_address,← upper_address]
  exact ⟨mem_union_left _ (mem_image_of_mem _ he),
    mem_union_right _ (mem_image.mpr ⟨∅,he,by simp⟩)⟩

theorem paid_measure {l : List (Finset α)} {h : List (Finset (Fin n))}
    (hp : ∀ q ∈ sampleAddresses ρ D z l, q ∈ h)
    (Y : Finset α) (hy : Y ∈ candidates l) : (measure ρ D z Y).Supported h := by
  obtain ⟨h₀,h₁⟩ := endpoints ρ D z l
  have ht : side D z Y ∪ side D z Yᶜ = D.region z := (sides D z Y).whole
  have hr : (rectangle ρ D z Y).Supported h := by
    refine MeasuredSample.Paid.supported ⟨hp _ h₀,?_,?_,?_⟩
    · rw [RestrictionAudit.union_active]
      exact hp _ (mem_union_left _ (mem_image_of_mem _ hy))
    · rw [RestrictionAudit.union_active]
      exact hp _ (mem_union_right _ (mem_image_of_mem _ hy))
    · rw [RestrictionAudit.union_active,RestrictionAudit.union_active,union_assoc,ht]
      exact hp _ h₁
  have hu := Form.combine_supported hr hr 1 1
  exact Form.combine_supported hu hu _ _

variable (hn : 2 ≤ n) (l : List (Finset α)) (v : Menu.Signs M.I)

def top (Y : Finset α) : Prop :=
  Y ∈ candidates l ∧ ∀ X ∈ candidates l,
    (v ⟨_,comparison_stock ρ D z M hn X Y⟩).2 = true

def best : Finset α :=
  if he : ∃ Y, top ρ D z M hn l v Y then he.choose else ∅

theorem best_mem : best ρ D z M hn l v ∈ candidates l := by
  unfold best
  split
  · next h => exact h.choose_spec.1
  · exact mem_insert_self _ _

theorem best_spec (f : Finset (Fin n) → ℝ) {h : List (Finset (Fin n))}
    (hp : ∀ q ∈ sampleAddresses ρ D z l, q ∈ h) (hv : v = observe M.target f h) :
    ∀ X ∈ candidates l, cutWidth (slabTable ρ D z f) X ≤
      cutWidth (slabTable ρ D z f) (best ρ D z M hn l v) := by
  have he (X Y : Finset α) (hx : X ∈ candidates l) (hy : Y ∈ candidates l) :
      (v ⟨_,comparison_stock ρ D z M hn X Y⟩).2 = true ↔
        cutWidth (slabTable ρ D z f) X ≤ cutWidth (slabTable ρ D z f) Y := by
    rw [hv,observe_form _ (minus_supported (paid_measure ρ D z hp X hx)
      (paid_measure ρ D z hp Y hy))]
    simp [eval_measure]
  have htop : ∃ Y, top ρ D z M hn l v Y := by
    obtain ⟨Y,hy,hs⟩ := exists_max_image (candidates l)
      (cutWidth (slabTable ρ D z f)) ⟨∅,mem_insert_self _ _⟩
    exact ⟨Y,hy,fun X hx => (he X Y hx hy).mpr (hs X hx)⟩
  intro X hx
  rw [best,dite_eq_left htop]
  exact (he X _ hx htop.choose_spec.1).mp (htop.choose_spec.2 X hx)

end
end SFM.SlabLocal
