module

public import SFM.MeasuredSampleBinScore
public import SFM.PriceTransportMaskFamily

/-!
# Restricting active signature representatives to one bin

An active representative is a member of its own signature. Since
the plain score is among the signed masks, it cannot leave the bin.
The partial inverse below therefore erases exactly the dummy. Its
construction also works when the ambient carrier has no labels.
-/

@[expose] public section
namespace SFM.MeasuredSample.Mesh.Bin

open Finset Repair Repair.Phases Repair.Phases.Scores
open scoped Classical
noncomputable section

variable {Ω ι Z β : Type} (e : ι ↪ Ω) (r : Ω → Option Ω)

def inverse (j : Ω) : Option ι :=
  if h : ∃ i, e i = j then some h.choose else none

def restrictRep (i : ι) := (r (e i)).bind (inverse e)

@[simp] theorem inverse_apply (i : ι) : inverse e (e i) = some i := by
  have hi : ∃ j, e j = e i := ⟨i,rfl⟩
  rw [inverse, dite_eq_left hi, e.injective hi.choose_spec]

@[simp] theorem restrict_some (i j : ι) :
    restrictRep e r i = some j ↔ r (e i) = some (e j) := by
  unfold restrictRep
  cases hr : r (e i) with
  | none => simp
  | some a =>
    change inverse e a = some j ↔ some a = some (e j)
    constructor
    · intro h
      rw [inverse] at h
      split at h
      · next he =>
        rw [← Option.some.inj h, he.choose_spec]
      · contradiction
    · intro h
      rw [Option.some.inj h, inverse_apply]

variable {s : Scores Ω (Signs Z)} {θ : ℝ} {b : ℕ} {e r}

theorem restrict_map (hb : s.InBin θ e b)
    (hbin : ∀ i j, r i = some j → s.raw .bin θ i = s.raw .bin θ j) (i : ι) :
    (restrictRep e r i).map e = r (e i) := by
  cases hi : r (e i) with
  | none => simp [restrictRep,hi]
  | some j =>
    obtain ⟨a,rfl⟩ := (hb j).mpr ((hbin _ _ hi).symm.trans (hb.mem i))
    rw [(restrict_some _ _ _ _).mpr hi]
    rfl

theorem restrict_none (hb : s.InBin θ e b)
    (hbin : ∀ i j, r i = some j → s.raw .bin θ i = s.raw .bin θ j) (i : ι) :
    restrictRep e r i = none ↔ r (e i) = none := by
  rw [← restrict_map hb hbin i]
  cases restrictRep e r i <;> simp

def keys (s : Scores Ω (Signs Z)) (θ : ℝ) (i : Ω) (j : Signs Z) :=
  PriceTransport.Mesh.key (s.signed j i) θ s.K

variable [Fintype Ω] [LinearOrder β] (t : Ω ↪ β) (ρ : Ω → ℝ) (w : ℝ)

def labels (s : Scores Ω (Signs Z)) (θ : ℝ) :=
  PriceTransport.Mesh.owner t ρ w (keys s θ)

theorem labels_mem {i j : Ω} (h : labels t ρ w s θ i = some j) :
    keys s θ j = keys s θ i :=
  (PriceTransport.Mesh.mem_fibre (keys s θ) i j).mp
    (PriceTransport.Mesh.owner_mem t ρ w (keys s θ) h).1

theorem labels_bin (hs : s.Balanced) (θ : ℝ) :
    ∀ i j, labels t ρ w s θ i = some j → s.raw .bin θ i = s.raw .bin θ j := by
  intro i j h
  have he := congrFun (labels_mem t ρ w h).symm none
  simpa only [keys,hs.plain_eq,raw] using he

variable [Fintype ι] [DecidableEq ι] [Fintype Z] [DecidableEq Ω]

omit [DecidableEq ι] [Fintype Z] in
theorem labels_respect (hs : s.Balanced) (hl : 0 ≤ θ) (e : ι ↪ Ω) :
    Respects (s.restrictMasks θ e) (restrictRep e (labels t ρ w s θ)) := by
  intro i j hij
  have he : keys s θ (e i) = keys s θ (e j) := by
    funext a
    apply (PriceTransport.Mesh.mask_iff _ _ hl (hs.bounds a (e i)).2 (hs.bounds a (e j)).2).mp
    intro k
    have h := hij (a,k)
    unfold restrictMasks at h
    constructor
    · intro hz
      exact (mem_filter.mp (h.mp (mem_filter.mpr ⟨mem_univ _,hz⟩))).2
    · intro hz
      exact (mem_filter.mp (h.mpr (mem_filter.mpr ⟨mem_univ _,hz⟩))).2
  exact congrArg (fun z : Option Ω => z.bind (inverse e))
    (PriceTransport.Mesh.owner_eq t ρ w (keys s θ) he)

omit [DecidableEq ι] [Fintype ι] in
theorem labels_concentrated (hs : s.Balanced) (hl : 0 ≤ θ) (e : ι ↪ Ω) :
    Concentrated (s.restrictCount θ e) (restrictRep e (labels t ρ w s θ)) := by
  intro i j a hi hj
  have he := (labels_mem t ρ w ((restrict_some _ _ _ _).mp hi)).symm.trans
    (labels_mem t ρ w ((restrict_some _ _ _ _).mp hj))
  simp only [restrictCount, Function.comp_apply, raw_count hs hl]
  exact sum_congr rfl (fun l _ => congrFun he l)

omit [DecidableEq Ω] [Fintype Z] in
theorem labels_ordered (p : Ω → ℕ) (δ : ℝ) (z : Z → Ω → ℝ) (l : ℕ) (θ : ℝ) :
    labels t ρ (PriceTransport.Mesh.scale l) (ordered (2^l) δ p z) θ =
      PriceTransport.Mesh.rep t ρ (LiveProgress.score z (center δ p)) l θ := by
  rfl

end
end SFM.MeasuredSample.Mesh.Bin
