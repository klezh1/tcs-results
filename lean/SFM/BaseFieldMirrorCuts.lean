module

public import SFM.BaseFieldMirrorDesign

/-!
# Recovering the local cut from an arbitrary physical interleaving

Filtering by either side preserves the range of the atom embedding.
The local ledger can therefore be used for the exact selected physical
interleaving, including its within-run permutations.
-/

@[expose] public section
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

theorem within {a : List B} {v : List ι}
    (hw : Path.Within S.tileKey (a.map L.e) v) : Path.Within R.tileKey a (v.map L.r) := by
  intro x
  have he (i : B) : (S.tileKey (L.e i) == x) = (R.tileKey i == x) := by rw [M.tile]
  apply List.map_injective_iff.mpr L.e.injective
  rw [← L.filter_map a (f := fun j => S.tileKey j == x) he, ← L.filter_map (v.map L.r) (f := fun j => S.tileKey j == x) he, L.range_within hw,hw]

omit [DecidableEq B] [Fintype δ] [DecidableEq δ] M in
theorem lift_rows {m : ℕ} {a : Fin m → List B} {u : Fin m → List ι}
    (hw : ∀ i, Path.Within S.tileKey ((a i).map L.e) (u i)) :
    rows u = (rows (fun i => (u i).map L.r)).map L.e := by
  rw [L.map_rows]
  congr 1
  funext i
  exact (L.range_within (hw i)).symm

theorem allowed (T : R.Design l) {v : List ι} (hv : (M.extend T).Allowed v) :
    T.Allowed (v.map L.r) ∧ (v.map L.r).map L.e = v := by
  obtain ⟨x,y,p,hx,hy,hl,hr⟩ := hv
  have hl := hl.trans (lift_rows (S := S) (a := T.bands.left) hx)
  have hr := hr.trans (lift_rows (S := S) (a := T.bands.right) hy)
  have he := L.range_shuffle hl hr
  refine ⟨⟨fun i => (x i).map L.r, fun i => (y i).map L.r, p ∘ L.e,
    fun i => M.within (hx i), fun i => M.within (hy i), ?_, ?_⟩, he⟩
  · apply List.map_injective_iff.mpr L.e.injective
    exact (L.filter_map (v.map L.r) (f := p) (g := p ∘ L.e) (fun _ => rfl)).symm.trans
      ((congrArg (List.filter p) he).trans hl)
  · apply List.map_injective_iff.mpr L.e.injective
    exact (L.filter_map (v.map L.r) (f := fun i => !p i)
      (g := fun i => !(p ∘ L.e) i) (fun _ => rfl)).symm.trans
      ((congrArg (List.filter (fun i => !p i)) he).trans hr)

theorem executable (T : R.Design l) (ht : T.Executable ∅) :
    (M.extend T).Executable L.pre := by
  intro v hv
  obtain ⟨ha,he⟩ := M.allowed T hv
  obtain ⟨a,hg,hr,hk,hp⟩ := ht _ ha
  refine ⟨a.map L.push,?_,M.ready hr,?_,?_⟩
  · rw [M.atom] at hg
    have hf := L.ledger hg
    rw [L.side_empty,M.output,he] at hf
    rw [M.target]
    exact hf
  · rw [anchors,hk,M.acts]
  · intro f hf t h
    have hh := hp _ (M.submodular hf) _ (M.supports T h)
    rw [M.score,M.score,M.output,he,← M.M_eq] at hh
    exact hh

end
end SFM.Repair.Port.Mirror
