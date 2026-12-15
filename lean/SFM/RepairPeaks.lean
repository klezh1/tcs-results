module

public import SFM.RepairReceipt

/-!
# Counting calibration events by distinct position-field pairs

The plain angle coordinate is a function of its own position.
The primary fields have two plateau values plus exceptional *pairs*.
Charging distinct pairs lets a single exceptional atom account for
all its original labels. Counting original exceptions separately
would lose this saving.
-/

@[expose] public section
namespace SFM.PriceTransport.Model

open Finset MeasuredSample Repair Repair.Phases Repair.Phases.Scores
open scoped Classical
noncomputable section

variable {α β γ ι Z : Type} [Fintype α] [Fintype β] [Fintype ι] [Fintype Z]
    [DecidableEq α] [DecidableEq β] [DecidableEq ι] [LinearOrder γ]
    {A : Model α β γ ι Z} {N T G : ℕ}

def Profile (p : α → ℕ) (v : α → ℝ) (T : ℕ) : Prop :=
  ∃ (a b : ℕ → ℝ) (E : Finset (ℕ × ℝ)), E.card ≤ T ∧
    ∀ i, v i = a (p i) ∨ v i = b (p i) ∨ (p i,v i) ∈ E

def Peaks (A : Model α β γ ι Z) (T : ℕ) : Prop :=
  ∀ j, Profile A.old (A.birth j) T

omit [DecidableEq α] [Fintype α] in
theorem Profile.map {p : α → ℕ} {v : α → ℝ} (h : Profile p v T) (g : ℕ → ℝ → ℝ) :
    Profile p (fun i => g (p i) (v i)) T := by
  obtain ⟨a,b,E,he,hv⟩ := h
  refine ⟨fun t => g t (a t),fun t => g t (b t),
    E.image (fun e => (e.1,g e.1 e.2)),card_image_le.trans he,?_⟩
  intro i
  rcases hv i with hi | hi | hi
  · exact .inl (congrArg _ hi)
  · exact .inr (.inl (congrArg _ hi))
  · exact .inr (.inr (mem_image.mpr ⟨_,hi,rfl⟩))

omit [DecidableEq α] in
theorem Profile.count {p : α → ℕ} {v : α → ℝ} (h : Profile p v T) :
    (univ.image (fun i => (p i,v i))).card ≤ 2 * (univ.image p).card + T := by
  obtain ⟨a,b,E,he,hv⟩ := h
  let A := (univ.image p).image (fun t => (t,a t))
  let B := (univ.image p).image (fun t => (t,b t))
  have hs : univ.image (fun i => (p i,v i)) ⊆ A ∪ B ∪ E := by
    intro e hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rcases hv i with h | h | h
    · rw [h]; exact mem_union_left _ (mem_union_left _
        (mem_image.mpr ⟨_,mem_image_of_mem p hi,rfl⟩))
    · rw [h]; exact mem_union_left _ (mem_union_right _
        (mem_image.mpr ⟨_,mem_image_of_mem p hi,rfl⟩))
    · exact mem_union_right _ h
  rw [two_mul]
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) he))

theorem Peaks.signs (h : A.Peaks T) (n : ℕ) (j : Signs Z) :
    Profile A.old ((A.before n).signed j) T := by
  rcases j with _ | ⟨b,k⟩
  · refine ⟨(A.before n).plain,(A.before n).plain,∅,by simp,fun _ => .inl ?_⟩
    simp [before,ordered,Mesh.normalize,LiveProgress.score,Scores.center]
  cases b
  · exact (h k).map (fun t z => (4:ℝ)⁻¹ * (t * A.step - z) + 3/2)
  · exact (h k).map (fun t z => (4:ℝ)⁻¹ * (t * A.step + z) + 3/2)

theorem Peaks.count (h : A.Peaks T) (n : ℕ) :
    let s := A.before n
    s.allEvents.card ≤ s.sites.card + Fintype.card (Signs Z) * (2 * s.sites.card + T) := by
  refine (card_union_le _ _).trans (Nat.add_le_add card_image_le ?_)
  rw [← card_univ]
  exact per_reader fun j _ => (h.signs n j).count

theorem Peaks.level (h : A.Peaks T) (n G : ℕ) :
    (A.installed n).card + (Bins.catalogue (A.before n)).card * G ≤
      events Z (univ.image A.old).card T * rate α Z G := by
  have he := h.count n
  have hc := stored_cost (A.old_balanced n) A.proj he
  have ht := Tie.initial (A.before n) A.priority A.resolve A.proj he
  have hb := Bins.initial (A.before n) he
  refine (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hc ht))
    (Nat.mul_le_mul_right _ hb)).trans_eq ?_
  simp only [levelBound, events, rate, sites, Model.before, ordered]
  ring

theorem Peaks.cost (h : A.Peaks T) (N G : ℕ) :
    (A.initialBook N).card + A.namesCharge N G ≤
      (N+1) * (events Z (univ.image A.old).card T * rate α Z G) := by
  refine (Nat.add_le_add_right card_biUnion_le _).trans ?_
  rw [namesCharge, ← sum_add_distrib]
  simpa only [card_range,nsmul_eq_mul,Nat.cast_id] using
    sum_le_card_nsmul (range (N+1))
      (fun n => (A.installed n).card + (Bins.catalogue (A.before n)).card * G)
      _ (fun n _ => h.level n G)

end
end SFM.PriceTransport.Model
