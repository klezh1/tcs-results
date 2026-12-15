module

public import SFM.BaseFieldMirrorScan

/-!
# Transporting comparison instructions and run bands

The target of a comparison may vary at use time. Only the local
measured instructions are copied. The transported bands retain the
same ordered slots and hence describe all legal cuts.
-/

@[expose] public section
namespace SFM.Repair.Port
open Finset BaseField Interleave PriceTransport PriceTransport.Pass BaseField.Slots
open scoped Classical
noncomputable section

variable {B α ι : Type} (L : Port B α ι)

theorem map_rows {m : ℕ} (a : Fin m → List B) :
    (rows a).map L.e = rows (fun i => (a i).map L.e) := by
  simp only [rows,List.map_flatten,List.map_ofFn,Function.comp_def]

theorem on_range {v : List ι} (hv : ∀ i ∈ v, ∃ b, L.e b = i) :
    (v.map L.r).map L.e = v := by
  rw [List.map_map]
  refine (List.map_congr_left ?_).trans (List.map_id v)
  intro i hi
  obtain ⟨b,rfl⟩ := hv i hi
  simp only [Function.comp_apply,L.left b,id]

theorem range_within {X : Type} [DecidableEq X] {tile : ι → X}
    {a : List B} {v : List ι} (hw : Path.Within tile (a.map L.e) v) :
    (v.map L.r).map L.e = v := by
  refine L.on_range (fun i hi => ?_)
  obtain ⟨b,_,he⟩ := List.mem_map.mp (hw.perm.mem_iff.mpr hi)
  exact ⟨b,he⟩

theorem range_shuffle {v : List ι} {p : ι → Bool} {a b : List B}
    (hl : v.filter p = a.map L.e) (hr : v.filter (fun i => !p i) = b.map L.e) :
    (v.map L.r).map L.e = v := by
  refine L.on_range (fun i hi => ?_)
  by_cases h : p i = true
  · have ht : i ∈ a.map L.e := hl ▸ List.mem_filter.mpr ⟨hi,h⟩
    obtain ⟨j,_,e⟩ := List.mem_map.mp ht
    exact ⟨j,e⟩
  · have ht : i ∈ b.map L.e := hr ▸ List.mem_filter.mpr ⟨hi,by simp [h]⟩
    obtain ⟨j,_,e⟩ := List.mem_map.mp ht
    exact ⟨j,e⟩

end
end SFM.Repair.Port

namespace SFM.Repair.Port.Mirror
open Finset BaseField Interleave PriceTransport PriceTransport.Pass BaseField.Slots
open scoped Classical
noncomputable section
variable {B α ι δ γ Z : Type} [DecidableEq B] [DecidableEq α]
    [Fintype δ] [DecidableEq δ] [Fintype γ] [DecidableEq γ] [Fintype Z]
    {L : Port B α ι} {R : Scene B B δ Z} {S : Scene α ι γ Z}
    (M : Mirror L R S)

include M
variable {l : List B}

theorem uniform {u : List B} (hu : R.Uniform u) : S.Uniform (u.map L.e) := by
  refine ⟨by simpa using hu.1,?_⟩
  intro i hi j hj
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hj
  rw [← M.key,← M.key]
  exact hu.2 x hx y hy

def bands (A : R.Bands l) : S.Bands (l.map L.e) where
  n := A.n
  m := A.m
  left i := (A.left i).map L.e
  right i := (A.right i).map L.e
  first := by rw [← L.map_rows,A.first,M.band]
  second := by rw [← L.map_rows,A.second,M.band]
  lkeys i := M.uniform (A.lkeys i)
  rkeys i := M.uniform (A.rkeys i)
  lcount := M.keys ▸ A.lcount
  rcount := M.keys ▸ A.rcount

def extend (T : R.Design l) : S.Design (l.map L.e) where
  bands := M.bands T.bands
  sorting := T.sorting.map L.push
  collection := T.collection.map L.push
  crossing := T.crossing.map L.push

theorem initial (T : R.Design l) : (M.extend T).initial = T.initial.map L.push := by
  simp only [extend,Scene.Design.initial,List.map_append]

omit [DecidableEq B] [Fintype δ] [DecidableEq δ] [Fintype γ] [DecidableEq γ] [Fintype Z] M in
theorem anchors (L : Port B α ι) (a : List (Instruction B B)) :
    (a.map L.push).map Instruction.anchor =
      (a.map Instruction.anchor).map (fun I => (L.push I).anchor) := by
  simp only [List.map_map,Function.comp_def,L.anchor]

theorem acts (T : R.Design l) :
    (M.extend T).acts = T.acts.map (fun I => (L.push I).anchor) := by
  rw [Scene.Design.acts,Scene.Design.acts,M.initial,anchors]

theorem L_eq (T : R.Design l) (f : Finset α → ℝ) (t : Instruction α ι → ℝ) :
    (M.extend T).L f t = T.L (f ∘ L.side) (stored t ∘ L.push) := by
  simp only [Scene.Design.L,M.acts,M.target,M.atom,BaseField.measuredBill,List.map_map,Function.comp_def,
    Instruction.anchor_cost,L.cost,stored]

theorem M_eq (T : R.Design l) (f : Finset α → ℝ) (t : Instruction α ι → ℝ) :
    (M.extend T).M f L.pre t = T.M (f ∘ L.side) ∅ (stored t ∘ L.push) := by
  rw [Scene.Design.M,Scene.Design.M,M.loss,M.gap,M.h,M.target,M.atom]
  exact congrArg (fun z => S.loss f L.pre (l.map L.e) + 16*z + 2*S.h*S.gap f L.pre (l.map L.e))
    (L.measuredStored f t T.collection)

theorem supports (T : R.Design l) {t : Instruction α ι → ℝ} (ht : (M.extend T).supports t) :
    T.supports (stored t ∘ L.push) := by
  intro I hi
  have hu := ht (L.push I).anchor (by rw [M.acts]; exact List.mem_map_of_mem hi)
  exact (L.phase I _).mp ((Instruction.anchor_phase _ _).mp hu)

theorem output (v : List B) :
    (Scene.Design.output R l v).map L.e =
      Scene.Design.output S (l.map L.e) (v.map L.e) := by
  simp only [Scene.Design.output,List.map_append,M.band]

end
end SFM.Repair.Port.Mirror
