module

public import SFM.BaseFieldGroup
public import SFM.BaseFieldPanelInstall
import Mathlib.Tactic.Positivity

/-!
# Collecting a side of an angular window

Install one pilot at the actual prefix of each uniform run. Every
permutation preserving the order inside each signature uses exactly
the same anchor list. This permits full permutation experiments after
installation. The priority and the weighted residual are unchanged.
-/

@[expose] public section
noncomputable section
namespace SFM.BaseField
open Finset Interleave PriceTransport SFM.PriceTransport.Path Slots
open scoped Classical

variable {α ι B Z : Type} [DecidableEq α] [Fintype B] [DecidableEq B] [Fintype Z]
    {ρ : Scene α ι B Z} {P : Finset α} {l v : List ι}
    {n : ℕ} {L L' : Fin n → List ι}

theorem Scene.Uniform.constant (h : ρ.Uniform l) : Panel.Constant ρ l := ⟨h.1,h.count⟩

namespace Collection

/-- Constant priority on each run makes a rearrangement cost zero
in the weighted potential. -/
theorem unchanged (hu : ∀ i, ρ.Uniform (L i)) (hp : ∀ i, (L i).Perm (L' i))
    (f : Finset α → ℝ) (P : Finset α) :
    ρ.residual f P (rows L) = ρ.residual f P (rows L') := by
  have he : priceScan ρ.atom ρ.label f P ρ.Y (rows L) =
      priceScan ρ.atom ρ.label f P ρ.Y (rows L') := by
    induction n generalizing P with
    | zero => simp [rows]
    | succ n ih =>
      have hh := (hu 0).residual (hp 0) f P
      rw [Scene.residual,Scene.residual,← sub_eq_zero,scanWeighted_change ρ.atom ρ.label f P
        (fun _ ↦ (hp 0).mem_iff),sub_eq_zero] at hh
      have ht := ih (L := fun i ↦ L i.succ) (L' := fun i ↦ L' i.succ)
        (fun i ↦ hu i.succ) (fun i ↦ hp i.succ) (P ∪ cover ρ.atom (L 0))
      simp only [rows,List.ofFn_succ,List.flatten_cons,priceScan,scan_append,
        ← Path.cover_perm ρ.atom (hp 0)] at ht ⊢
      exact congrArg₂ (· + ·) hh.symm ht
  rw [Scene.residual,Scene.residual,← sub_eq_zero,scanWeighted_change ρ.atom ρ.label f P
    (fun _ ↦ (Panel.rows_perm hp).mem_iff),sub_eq_zero]
  exact he.symm

/-- A reusable installation for a whole side. -/
theorem install (h : ρ.Segment P (rows L)) (hu : ∀ i, ρ.Uniform (L i)) :
    ∃ a : List (Instruction α ι), ρ.Ready a ∧ a.length = n ∧
      (∀ f, IsSubmodular f → bill ρ.atom f a ≤ ρ.collectionFactor * ρ.residual f P (rows L)) ∧
      ∀ L' : Fin n → List ι, (∀ i, Within ρ.tileKey (L i) (L' i)) →
        ∃ b, Ledger ρ.atom P (rows L) (rows L') b ∧
          b.map Instruction.anchor = a.map Instruction.anchor := by
  induction n generalizing P with
  | zero =>
    refine ⟨[],Scene.Ready.empty,rfl,?_,?_⟩
    · intro f hf
      simpa only [bill,List.map_nil,List.sum_nil] using
        mul_nonneg ρ.collectionFactor_nn (h.residual_nn hf)
    · intro L' _
      exact ⟨[],by simpa [rows] using (Ledger.idle (A := ρ.atom) (P := P) (u := [])),rfl⟩
  | succ n ih =>
    let tail (i : Fin n) := L i.succ
    have ht : rows L = L 0 ++ rows tail := by simp [rows,tail,List.ofFn_succ]
    rw [ht] at h
    obtain ⟨I,hp,hs,_,hr,hwithin,hbill⟩ := Scene.install_collection h.split.1 (hu 0)
    obtain ⟨a,hra,hlen,hcap,ha⟩ := ih (L := tail) h.split.2.1 (fun i ↦ hu i.succ)
    refine ⟨[I] ++ a,hr.append hra,by simp [hlen],?_,?_⟩
    · intro f hf
      rw [bill_append,ht]
      apply le_trans _ (mul_le_mul_of_nonneg_left (h.append_bound hf) ρ.collectionFactor_nn)
      rw [mul_add]
      apply add_le_add _ (hcap f hf)
      simpa [bill] using hbill f hf
    · intro L' hw
      let tail' (i : Fin n) := L' i.succ
      have ht' : rows L' = L' 0 ++ rows tail' := by simp [rows,tail',List.ofFn_succ]
      obtain ⟨b,hb,he⟩ := ha tail' (fun i ↦ hw i.succ)
      let J := I.reorder (L 0) (L' 0) (hwithin _ (hw 0))
      have hj : Ledger ρ.atom P (L 0) (L' 0) [J] := Ledger.one J hp
      have he' : J.anchor = I.anchor :=
        I.anchor_reorder (by rw [hs]) (hwithin _ (hw 0))
      refine ⟨[J] ++ b,?_,?_⟩
      · rw [ht,ht']
        exact hj.append hb
      · simp [he',he]

end Collection
end SFM.BaseField
end

