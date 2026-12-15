module

public import SFM.BaseFieldCollection
import Mathlib.Tactic.Positivity

/-!
# Both side collections and the terminal crossing

The installed lists are chosen from the public scene alone. Their
anchored instructions determine the charged comparisons for every
subsequent permutation of the tiles on either side and every stable
interleaving of the two resulting lists. The score guarantee uses the
measured collection cap and the one four-corner mass of the whole pair.
-/

@[expose] public section
noncomputable section
namespace SFM.BaseField
open Finset Interleave PriceTransport SFM.PriceTransport.Path Slots
open scoped Classical

variable {α ι B Z : Type} [DecidableEq α] [Fintype B] [DecidableEq B] [Fintype Z]
    {ρ : Scene α ι B Z} {P : Finset α} {l v : List ι}
    {n m : ℕ} {L L' : Fin n → List ι} {R R' : Fin m → List ι}

namespace Collection

theorem both_unchanged (hl : ∀ i, ρ.Uniform (L i)) (hr : ∀ j, ρ.Uniform (R j))
    (pl : ∀ i, (L i).Perm (L' i)) (pr : ∀ j, (R j).Perm (R' j))
    (f : Finset α → ℝ) (P : Finset α) :
    ρ.residual f P (rows L ++ rows R) = ρ.residual f P (rows L' ++ rows R') := by
  have hp := Panel.rows_perm pl
  have hq := Panel.rows_perm pr
  have he := unchanged hl pl f P
  have he' := unchanged hr pr f (P ∪ cover ρ.atom (rows L))
  rw [Scene.residual,Scene.residual,← sub_eq_zero,scanWeighted_change ρ.atom ρ.label f P
    (fun _ ↦ hp.mem_iff),sub_eq_zero] at he
  rw [Scene.residual,Scene.residual,← sub_eq_zero,scanWeighted_change ρ.atom ρ.label f _
    (fun _ ↦ hq.mem_iff),sub_eq_zero] at he'
  rw [Scene.residual,Scene.residual,← sub_eq_zero,scanWeighted_change ρ.atom ρ.label f P
    (fun _ ↦ (hp.append hq).mem_iff),sub_eq_zero]
  simp only [priceScan,scan_append,← Path.cover_perm ρ.atom hp] at he he' ⊢
  exact congrArg₂ (· + ·) he he'

omit [DecidableEq α] in
theorem same_phase {a b : List (Instruction α ι)} (t : Instruction α ι → ℝ)
    (he : a.map Instruction.anchor = b.map Instruction.anchor)
    (ht : ∀ I ∈ b, I.phase (stored t I)) :
    ∀ I ∈ a, I.phase (stored t I) := by
  intro I hi
  have hi' : I.anchor ∈ b.map Instruction.anchor := he ▸ List.mem_map_of_mem hi
  obtain ⟨J,hJ,hk⟩ := List.mem_map.mp hi'
  have hp : J.anchor.phase (stored t J.anchor) := by simpa using ht J hJ
  rw [hk] at hp
  simpa using hp

theorem ready {a b : List (Instruction α ι)} (h : ρ.Ready b)
    (he : a.map Instruction.anchor = b.map Instruction.anchor) : ρ.Ready a :=
  h.of_anchor fun _ hi ↦ he ▸ List.mem_map_of_mem hi

theorem two_sides (h : ρ.Segment P (rows L ++ rows R))
    (hl : ∀ i, ρ.Uniform (L i)) (hr : ∀ j, ρ.Uniform (R j)) :
    ∃ a : List (Instruction α ι), ρ.Ready a ∧ a.length = n+m ∧
      (∀ f, IsSubmodular f → bill ρ.atom f a ≤
        ρ.collectionFactor * ρ.residual f P (rows L ++ rows R)) ∧
      ∀ (L' : Fin n → List ι) (R' : Fin m → List ι),
        (∀ i, Within ρ.tileKey (L i) (L' i)) → (∀ j, Within ρ.tileKey (R j) (R' j)) →
        ∃ b, Ledger ρ.atom P (rows L ++ rows R) (rows L' ++ rows R') b ∧
          b.map Instruction.anchor = a.map Instruction.anchor := by
  obtain ⟨a,ha,na,ca,sa⟩ := install h.split.1 hl
  obtain ⟨b,hb,nb,cb,sb⟩ := install h.split.2.1 hr
  refine ⟨a ++ b,ha.append hb,by rw [List.length_append,na,nb],?_,?_⟩
  · intro f hf
    rw [bill_append]
    apply (add_le_add (ca f hf) (cb f hf)).trans
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (h.append_bound hf) ρ.collectionFactor_nn
  · intro L' R' hl' hr'
    obtain ⟨a',ha',ea⟩ := sa L' hl'
    obtain ⟨b',hb',eb⟩ := sb R' hr'
    exact ⟨a' ++ b',ha'.append hb',by rw [List.map_append,List.map_append,ea,eb]⟩

/-- The bound for the actual requested interleaving, without building a
hypothetical trajectory of intermediate full crossings. -/
theorem crossing_loss [DecidableEq ι] (h : ρ.Segment P (rows L ++ rows R))
    (hL : ∀ i, (L i).Perm (L' i)) (hR : ∀ j, (R j).Perm (R' j))
    (p : ι → Bool) (hl : v.filter p = rows L') (hr : v.filter (fun i ↦ !p i) = rows R')
    {f : Finset α → ℝ} (hf : IsSubmodular f) :
    |ρ.score f P v - ρ.score f P (rows L' ++ rows R')| ≤
      mass f P (cover ρ.atom (rows L)) (cover ρ.atom (rows R)) * (2*ρ.h) := by
  have hp := Panel.rows_perm hL
  have hq := Panel.rows_perm hR
  have hm : (rows L' ++ rows R').Perm v := by
    rw [← hl,← hr]
    exact List.filter_append_perm p v
  have hv := ((hp.append hq).trans hm).nodup h.nodup
  have hd := (h.perm (hp.append hq)).split.2.2
  have hh := ρ.tracks.positive.le.trans ρ.pitch
  rw [Path.cover_perm ρ.atom hp,Path.cover_perm ρ.atom hq]
  exact stable_span ρ.atom hf P p (ρ.q ∘ ρ.label) hv hl hr hd
    (mul_nonneg zero_le_two hh) (fun _ _ _ _ ↦ abs_sub_le_iff.mpr ⟨ρ.span _ _,ρ.span _ _⟩)

end Collection

variable [Fintype ι] [DecidableEq ι] [Nonempty Z]

theorem terminal (h : ρ.Segment P (rows L ++ rows R))
    (hl : ∀ i, ρ.Uniform (L i)) (hr : ∀ j, ρ.Uniform (R j)) :
    ∃ a c : List (Instruction α ι), ρ.Ready a ∧ ρ.Ready c ∧
      a.length = n+m ∧ c.length = n*m ∧
      (∀ f, IsSubmodular f → bill ρ.atom f a ≤
        ρ.collectionFactor * ρ.residual f P (rows L ++ rows R)) ∧
      (∀ f, IsSubmodular f → bill ρ.atom f c ≤ (n:ℝ)*m*Panel.amount ρ P L R f) ∧
      ∀ (L' : Fin n → List ι) (R' : Fin m → List ι),
        (∀ i, Within ρ.tileKey (L i) (L' i)) → (∀ j, Within ρ.tileKey (R j) (R' j)) →
        ∀ (v : List ι) (p : ι → Bool), v.filter p = rows L' →
          v.filter (fun x ↦ !p x) = rows R' →
        ∃ b, Ledger ρ.atom P (rows L ++ rows R) v b ∧ ρ.Ready b ∧
          b.map Instruction.anchor = (a ++ c).map Instruction.anchor ∧
          ∀ f, IsSubmodular f → ∀ t : Instruction α ι → ℝ, (∀ I ∈ a, I.phase (stored t I)) →
            |ρ.score f P v - ρ.score f P (rows L ++ rows R)| ≤
              16 * measuredBill ρ.atom f (stored t) a +
              mass f P (cover ρ.atom (rows L)) (cover ρ.atom (rows R)) * (2*ρ.h) := by
  obtain ⟨a,ha,na,ca,sa⟩ := Collection.two_sides h hl hr
  obtain ⟨I,hI,hc,nc,_,cc⟩ := Panel.install h (fun i ↦ (hl i).constant) (fun j ↦ (hr j).constant)
  refine ⟨a,Panel.entries I,ha,hc,na,nc,ca,cc,?_⟩
  intro L' R' jl jr v p hj hk
  obtain ⟨a',ha',ea⟩ := sa L' R' jl jr
  have pl := fun i ↦ (jl i).perm
  have pr := fun j ↦ (jr j).perm
  have hm : (rows L' ++ rows R').Perm v := by
    rw [← hj,← hk]
    exact List.filter_append_perm p v
  have hv := (ha'.perm.trans hm).nodup h.nodup
  obtain ⟨c',hc',ec⟩ := hI.interleave pl pr p hv hj hk
  have ra := Collection.ready ha ea
  have rc := Collection.ready hc ec
  refine ⟨a' ++ c',ha'.join hc',ra.append rc,by rw [List.map_append,List.map_append,ea,ec],?_⟩
  intro f hf t ht
  have ha'' := ha'.score_bound ra (stored t) (Collection.same_phase t ea ht) hf
  rw [(Panel.share ea ρ.atom f t).2.2.1] at ha''
  have hc'' := Collection.crossing_loss h pl pr p hj hk hf
  rw [add_comm]
  exact (abs_sub_le _ _ _).trans (add_le_add hc'' ha'')

end SFM.BaseField
end

