module

public import SFM.FiniteMenu

/-!
# Public and measured data at a finite menu

A public datum is determined by a finite set of supported sign tests.
A measured scalar is the value of a supported rational affine form
whose identity is public. In particular knowing the form does not give
the strategy a real-number oracle for its value. The signs needed for
a subsequent comparison are chosen uniformly over all possible forms,
before the unknown table or prior is chosen.
-/

@[expose] public section
namespace SFM.MeasuredSample

open Finset Kernels
open scoped Classical
noncomputable section

abbrev Table (α : Type) := Finset α → ℝ
abbrev History (α : Type) := List (Finset α)
abbrev Forms (α : Type) := Finset (Form (Finset α))

variable {α β γ δ : Type} [Fintype α]
    {h l : History α} {u v : Table α → ℝ}

/-- Use any enlargement of the observation list, and any history
containing the required entries. -/
def Public (h : History α) (w : Table α → β) : Prop :=
  ∃ F : Forms α, ∀ G : Forms α, F ⊆ G → ∀ l : History α, h ⊆ l →
    ∀ f g : Table α, FiniteMenu.observe G f l = FiniteMenu.observe G g l → w f = w g

namespace Public

theorem const (h : History α) (c : β) : Public h (fun _ => c) :=
  ⟨∅, fun _ _ _ _ _ _ _ => rfl⟩

theorem mono {w : Table α → β} (hw : Public h w) (hl : h ⊆ l) : Public l w := by
  obtain ⟨F, hF⟩ := hw
  exact ⟨F, fun G hG t ht => hF G hG t (fun {_} hq => ht (hl hq))⟩

theorem map {w : Table α → β} (hw : Public h w) (a : β → γ) :
    Public h (fun f => a (w f)) := by
  obtain ⟨F, hF⟩ := hw
  exact ⟨F, fun G hG l hl f g he => congrArg a (hF G hG l hl f g he)⟩

theorem map₂ {w : Table α → β} {z : Table α → γ} (hw : Public h w) (hz : Public h z)
    (a : β → γ → δ) : Public h (fun f => a (w f) (z f)) := by
  obtain ⟨F, hF⟩ := hw
  obtain ⟨E, hE⟩ := hz
  refine ⟨F ∪ E, fun G hG l hl f g he => ?_⟩
  change a (w f) (z f) = a (w g) (z g)
  rw [hF G (union_subset_iff.mp hG).1 l hl f g he, hE G (union_subset_iff.mp hG).2 l hl f g he]

theorem vector {ι : Type} [Fintype ι] {w : Table α → ι → β}
    (hw : ∀ i, Public h (fun f => w f i)) : Public h w := by
  choose F hF using hw
  refine ⟨univ.biUnion F, fun G hG l hl f g he => ?_⟩
  funext i
  exact hF i G (fun _ ha => hG (mem_biUnion.mpr ⟨i, mem_univ _, ha⟩)) l hl f g he

/-- An unrealizable sign vector is completed by a fixed table. -/
theorem decode {w : Table α → β} (hw : Public h w) :
    ∃ F : Forms α, ∀ G : Forms α, F ⊆ G → ∀ l : History α, h ⊆ l →
      ∃ r : Menu.Signs ↥G → Table α, ∀ f, w (r (FiniteMenu.observe G f l)) = w f := by
  obtain ⟨F, hF⟩ := hw
  refine ⟨F, fun G hG l hl => ?_⟩
  let r := fun a => if ha : ∃ x, FiniteMenu.observe G x l = a then ha.choose else (0 : Table α)
  refine ⟨r, fun f => hF G hG l hl _ _ ?_⟩
  have hf : ∃ x, FiniteMenu.observe G x l = FiniteMenu.observe G f l := ⟨f, rfl⟩
  simp only [r, dite_eq_left hf, hf.choose_spec]

/-- In particular the set of possible public values is finite. -/
theorem finite {w : Table α → β} (hw : Public h w) :
    ∃ U : Finset β, ∀ f, w f ∈ U := by
  obtain ⟨F, hF⟩ := hw.decode
  obtain ⟨r, hr⟩ := hF F (Subset.refl _) h (List.Subset.refl _)
  refine ⟨univ.image (fun a => w (r a)), fun f => ?_⟩
  exact mem_image.mpr ⟨FiniteMenu.observe F f h, mem_univ _, hr f⟩

end Public

/-- The expression code can vary with public information. -/
def Measured (h : History α) (u : Table α → ℝ) : Prop :=
  ∃ a : Table α → Form (Finset α), Public h a ∧
    ∀ f, (a f).Supported h ∧ (a f).eval f = u f

namespace Measured

theorem mono (hu : Measured h u) (hl : h ⊆ l) : Measured l u := by
  obtain ⟨a, ha, hu⟩ := hu
  exact ⟨a, ha.mono hl, fun f =>
    ⟨FiniteMenu.support_mono (hu f).1 (fun _ hq => hl hq), (hu f).2⟩⟩

theorem const (h : History α) (c : ℚ) : Measured h (fun _ => (c : ℝ)) :=
  ⟨fun _ => FiniteMenu.const c, Public.const _ _, fun f =>
    ⟨FiniteMenu.const_supported _, FiniteMenu.eval_const _ f⟩⟩

theorem zero (h : History α) : Measured h (fun _ => 0) := by
  simpa only [Rat.cast_zero] using const h 0

theorem nat (h : History α) (n : ℕ) : Measured h (fun _ => (n : ℝ)) := by
  simpa only [Rat.cast_natCast] using const h n

theorem entry {q : Finset α} (hq : q ∈ h) : Measured h (fun f => f q) :=
  ⟨fun _ => FiniteMenu.entry q, Public.const _ _, fun f =>
    ⟨FiniteMenu.entry_supported hq, FiniteMenu.eval_entry _ f⟩⟩

theorem combine (hu : Measured h u) (hv : Measured h v) (c d : ℚ) :
    Measured h (fun f => (c : ℝ) * u f + (d : ℝ) * v f) := by
  obtain ⟨a, ha, hu⟩ := hu
  obtain ⟨b, hb, hv⟩ := hv
  refine ⟨_, ha.map₂ hb (fun x y => x.combine y c d), fun f =>
    ⟨Form.combine_supported (hu f).1 (hv f).1 _ _, ?_⟩⟩
  rw [Form.eval_combine, (hu f).2, (hv f).2]

theorem add (hu : Measured h u) (hv : Measured h v) :
    Measured h (fun f => u f + v f) := by
  simpa only [Rat.cast_one, one_mul] using hu.combine hv 1 1

theorem sub (hu : Measured h u) (hv : Measured h v) :
    Measured h (fun f => u f - v f) := by
  simpa only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul, sub_eq_add_neg]
    using hu.combine hv 1 (-1)

theorem scale (c : ℚ) (hu : Measured h u) :
    Measured h (fun f => (c : ℝ) * u f) := by
  simpa only [Rat.cast_zero, zero_mul, add_zero] using hu.combine hu c 0

theorem mul_nat (n : ℕ) (hu : Measured h u) :
    Measured h (fun f => (n : ℝ) * u f) := by
  simpa only [Rat.cast_natCast] using hu.scale n

theorem neg (hu : Measured h u) : Measured h (fun f => -u f) := by
  simpa only [Rat.cast_neg, Rat.cast_one, neg_one_mul] using hu.scale (-1)

theorem div_nat (n : ℕ) (hu : Measured h u) :
    Measured h (fun f => u f / (n : ℝ)) := by
  simpa only [Rat.cast_inv, Rat.cast_natCast, inv_mul_eq_div] using hu.scale (n : ℚ)⁻¹

theorem nonneg (hu : Measured h u) : Public h (fun f => 0 ≤ u f) := by
  obtain ⟨a, ha, hv⟩ := hu
  obtain ⟨E, hE⟩ := ha.finite
  obtain ⟨F, hF⟩ := ha
  refine ⟨F ∪ E, fun G hG l hl f g he => ?_⟩
  have heq := hF G (union_subset_iff.mp hG).1 l hl f g he
  have hmem := (union_subset_iff.mp hG).2 (hE f)
  have hs := FiniteMenu.support_mono (hv f).1 (fun _ hq => hl hq)
  apply propext
  change 0 ≤ u f ↔ 0 ≤ u g
  rw [← (hv f).2, ← (hv g).2, ← heq]
  exact (FiniteMenu.sign_congr hmem hs he).1

theorem le (hu : Measured h u) (hv : Measured h v) : Public h (fun f => u f ≤ v f) := by
  simpa only [sub_nonneg] using (hv.sub hu).nonneg

theorem lt (hu : Measured h u) (hv : Measured h v) : Public h (fun f => u f < v f) := by
  simpa only [not_le] using (hv.le hu).map Not

theorem branch {p : Table α → Prop} [∀ f, Decidable (p f)]
    (hp : Public h p) (hu : Measured h u) (hv : Measured h v) :
    Measured h (fun f => if p f then u f else v f) := by
  obtain ⟨a, ha, hu⟩ := hu
  obtain ⟨b, hb, hv⟩ := hv
  refine ⟨_, hp.map₂ (ha.map₂ hb Prod.mk) (fun t z => if t then z.1 else z.2), fun f => ?_⟩
  by_cases ht : p f <;> simp only [ht, ↓reduceIte, hu f, hv f, and_self]

theorem abs (hu : Measured h u) : Measured h (fun f => |u f|) := by
  have he : (fun f => |u f|) = (fun f => if 0 ≤ u f then u f else -u f) := by
    funext f
    split
    · exact abs_of_nonneg ‹_›
    · exact abs_of_neg (lt_of_not_ge ‹_›)
  rw [he]
  exact branch hu.nonneg hu hu.neg

theorem max (hu : Measured h u) (hv : Measured h v) :
    Measured h (fun f => max (u f) (v f)) := by
  simpa only [max_def] using branch (hu.le hv) hv hu

end Measured
end
end SFM.MeasuredSample
