module
public import SFM.SparseJobInstall

/-!
# The physical program for any public ticket

An enlargement with no labels uses the empty instruction stream.
In a nonempty enlargement the choice of the default label outside
the window has no effect on the actions.
-/

@[expose] public section
namespace SFM.Sparse.Parity.Plan
open Finset BaseField BaseField.Slots Board Widths
open scoped Classical
noncomputable section

variable {ι Y Z V : Type} [Fintype ι] [DecidableEq ι] [Fintype Y] [Fintype Z] [Nonempty Z]
  [DecidableEq V] {K M b : ℕ} {q : ι → ℝ} {R : ℕ → ℝ} {h : ℕ → ℕ}
  {U : Finset ι} {φ : ℕ → ι → ℝ} {ζ ε : ℝ}
  (P : Plan q φ K M h R ζ U ε b) (i : Families K) (w : Rows M)
  {s : Budget.Scale} {n m N : ℕ} {D : ι → ι → ℝ} {a δ u C : ℝ}
  {y : Y → ι → ℝ} {z : Z → ι → ℝ} {A : ι → Finset V} {L : List ι}
  (B : Prepared s n m N a δ u (R i.1) C D q y z)
  (H : Reference n A q L) (x : P.Ticket i w) (j k : Fin m)

def program :
    Job Y Z s n (R i.1) u C D q A (priorAtoms A (R i.1) i.2 w q)
      (Parity.selected (R i.1) i.2 w q L) :=
  if hb : Nonempty (Region (R i.1) i.2 w q) then
    B.activeJob H i.2 w j k (P.negativeMask i w x) (P.positiveMask i w x) (Classical.choice hb)
  else B.blankJob H i.2 w hb

theorem bands :
    let T := (P.program i w B H x j k).S
    let l := Parity.selected (R i.1) i.2 w q L
    let e := labels (R i.1) i.2 w q
    let F := P.negativeMask i w x
    let G := P.positiveMask i w x
    (T.band l 2).toFinset = (F \ G).map e ∧
    (T.band l 1).toFinset = (G \ F).map e ∧
    (T.band l 3).toFinset = (F ∩ G).map e := by
  dsimp only
  unfold program
  by_cases hb : Nonempty (Region (R i.1) i.2 w q)
  · rw [dite_eq_left hb]
    exact B.band_set A H.disjoint i.2 w j k _ _ (Classical.choice hb) H.all
  · rw [dite_eq_right hb]
    have hz (c : ℕ) :
        ((B.blank A H.disjoint).band (Parity.selected (R i.1) i.2 w q L) c).toFinset = ∅ := by
      ext i
      rw [List.mem_toFinset,Scene.band_mem,Prepared.no_atoms hb]
      simp
    have he (S : Finset (Region (R i.1) i.2 w q)) : S.map (labels (R i.1) i.2 w q) = ∅ := by
      ext t
      rw [mem_map]
      constructor
      · rintro ⟨r,_,_⟩
        exact (hb ⟨r⟩).elim
      · simp
    exact ⟨(hz 2).trans (he _).symm,(hz 1).trans (he _).symm,(hz 3).trans (he _).symm⟩

theorem signature_eq {t : ι} (ht : t ∈ Parity.selected (R i.1) i.2 w q L) :
    (P.program i w B H x j k).S.tileKey t =
      signature N (midpoint a δ u) u q (fields s (R i.1) N a δ u j k q y z) t := by
  unfold program
  by_cases hb : Nonempty (Region (R i.1) i.2 w q)
  · rw [dite_eq_left hb]
    exact B.global_slot A H.disjoint i.2 w j k _ _ (Classical.choice hb) ht
  · rw [Prepared.no_atoms hb] at ht
    exact (List.not_mem_nil ht).elim

theorem shores :
    let T := (P.program i w B H x j k).S
    let l := Parity.selected (R i.1) i.2 w q L
    let t := (P.strips i w).get x
    (T.band l 2).toFinset = Strip.left q (φ i.1) t.1 t.2 ∧
    (T.band l 1).toFinset = Strip.right q (φ i.1) t.1 t.2 := by
  obtain ⟨hl,hr,_⟩ := P.bands i w B H x j k
  exact ⟨hl.trans (P.lift_exclusive i w x).1,hr.trans (P.lift_exclusive i w x).2⟩

theorem start_eq :
    let T := (P.program i w B H x j k).S
    let l := Parity.selected (R i.1) i.2 w q L
    let t := (P.strips i w).get x
    Scene.Bands.start T l (priorAtoms A (R i.1) i.2 w q) =
      (common q (φ i.1) t.1 t.2).biUnion A := by
  dsimp only [Scene.Bands.start,priorAtoms]
  rw [(P.program i w B H x j k).atoms,cover_set,(P.bands i w B H x j k).2.2,
    ← union_biUnion,P.lift_common]

end
end SFM.Sparse.Parity.Plan
