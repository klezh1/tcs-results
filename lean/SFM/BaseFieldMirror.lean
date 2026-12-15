module

public import SFM.RepairPortLedger
public import SFM.BaseFieldBuild
public import SFM.LiveProgressRemap

/-!
# Local and physical copies of the same comparison problem

A local instruction is expressed on singleton atoms. Its physical
interpretation expands those atoms and adds a common prefix. Labels may
also be renamed. This statement separates the label map from the atom
embedding, so it applies to the enlarged region of an angular probe.
-/

@[expose] public section
namespace SFM.Repair.Port
open Finset BaseField Interleave PriceTransport PriceTransport.Pass BaseField.Slots
open scoped Classical
noncomputable section
variable {B α ι δ γ Z : Type} [DecidableEq B] [DecidableEq α]
    [Fintype δ] [DecidableEq δ] [Fintype γ] [DecidableEq γ] [Fintype Z]
    {L : Port B α ι} {R : Scene B B δ Z} {S : Scene α ι γ Z}

structure Mirror (L : Port B α ι) (R : Scene B B δ Z) (S : Scene α ι γ Z) where
  e : δ ≃ γ
  atom : R.atom = atOne
  target : S.atom = L.atom
  free : ∀ i, Disjoint L.pre (L.atom (L.e i))
  label : ∀ i, e (R.label i) = S.label (L.e i)
  distance : ∀ i j, S.cost (L.e i) (L.e j) ≤ R.cost i j
  q : ∀ i, R.q i = S.q (e i)
  z : ∀ w i, R.z w i = S.z w (e i)
  left : ∀ i, i ∈ R.F ↔ e i ∈ S.F
  right : ∀ i, i ∈ R.G ↔ e i ∈ S.G
  C : R.C = S.C
  N : R.N = S.N
  b : R.b = S.b
  u : R.u = S.u
  h : R.h = S.h
  n : R.n = S.n
  d : R.d = S.d
  depth : R.depth = S.depth

namespace Mirror
variable (M : Mirror L R S)
include M

theorem K : R.K = S.K := by rw [Scene.K,Scene.K,M.n,M.depth]

theorem category_eq (i : δ) : category R.F R.G i = category S.F S.G (M.e i) := by
  simp only [category,M.left,M.right]

theorem score_val (v : Z × Bool) (i : δ) :
    Slots.score R.q R.z v i = Slots.score S.q S.z v (M.e i) := by
  unfold Slots.score
  split <;> simp only [Pi.add_apply,Pi.sub_apply,M.q,M.z]

theorem tile (i : B) : R.tileKey i = S.tileKey (L.e i) := by
  funext v
  simp only [Scene.tileKey,Function.comp_apply,signature,M.N,M.b,M.u,M.score_val,M.label]

theorem slot {m : ℕ} (k : (Z × Bool) × Fin m) (i : δ) :
    i ∈ masks m R.b R.u R.q R.z k ↔ M.e i ∈ masks m S.b S.u S.q S.z k := by
  simp only [masks,Widths.mem_upperSet,M.score_val,M.b,M.u]

theorem tally_eq {m : ℕ} (i : δ) :
    tally m R.b R.u R.q R.z i = tally m S.b S.u S.q S.z (M.e i) := by
  simp only [tally,CountSort.count,M.slot]

theorem key_eq (i : δ) :
    Slots.key R.N R.b R.u R.q R.z R.F R.G i =
      Slots.key S.N S.b S.u S.q S.z S.F S.G (M.e i) := by
  rw [Slots.key,Slots.key,M.category_eq,M.N,M.tally_eq]

theorem key (i : B) : R.key i = S.key (L.e i) := by
  simp only [Scene.key,Function.comp_apply,M.key_eq,M.label]

theorem keys : R.keys = S.keys := by
  unfold Scene.keys Slots.keys
  have he : univ.image (Slots.key R.N R.b R.u R.q R.z R.F R.G) =
      univ.image (Slots.key S.N S.b S.u S.q S.z S.F S.G) := by
    ext i
    simp only [mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨a,rfl⟩; exact ⟨M.e a,(M.key_eq a).symm⟩
    · rintro ⟨a,rfl⟩; obtain ⟨b,rfl⟩ := M.e.surjective a; exact ⟨b,M.key_eq b⟩
  rw [he]

theorem sorted (l : List B) : (R.sorted l).map L.e = S.sorted (l.map L.e) := by
  unfold Scene.sorted Runs.order
  rw [M.keys,List.map_flatMap]
  apply congrArg (fun g => S.keys.flatMap g)
  funext i
  exact (L.filter_map l (fun b => by rw [M.key])).symm

theorem band (l : List B) (c : ℕ) :
    (R.band l c).map L.e = S.band (l.map L.e) c := by
  rw [Scene.band,Scene.band,← M.sorted]
  unfold Runs.group
  symm
  apply L.filter_map
  intro i
  simp only [Function.comp_apply,M.category_eq,M.label]

theorem positions (l : List B) : R.positions l = S.positions (l.map L.e) := by
  have he : (S.q ∘ S.label) ∘ L.e = R.q ∘ R.label := by
    funext i
    simp only [Function.comp_apply,M.q,M.label]
  rw [Scene.positions,Scene.positions,Runs.occupied,Runs.occupied,List.map_map,he]

end Mirror
end
end SFM.Repair.Port
