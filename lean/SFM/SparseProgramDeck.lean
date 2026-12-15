module
public import SFM.SparseProgram
public import SFM.BaseFieldDeckCuts

/-!
# Both permutation clocks of an installed sparse family

Each window contributes its own public design, independent of the
subsequent activation tapes. A group is a nonempty constant-key
run and a tile is a full signed-signature class within that run.
-/

@[expose] public section
namespace SFM.Sparse.Parity.Plan
open Finset BaseField BaseField.Slots Board Slab LiveProgress PressureAssembly
open scoped Classical
noncomputable section

variable {α ι σ β Ω Y Z : Type} [Fintype ι] [DecidableEq ι] [Fintype Y] [Fintype Z]
  [Nonempty Z] [Fintype α] [DecidableEq α] [Fintype σ] [LinearOrder β]
  {D : Layout α ι σ} {ord : α ↪ β} {scale : Slab.Scale ι}
  {K M b : ℕ} {R : ℕ → ℝ} {h : ℕ → ℕ} {U : Finset ι} {φ : ℕ → ι → ℝ} {ζ ε : ℝ}
  {P : Plan D.q φ K M h R ζ U ε b} (A : Frame D ord scale Ω)
  (Q : P.Decision A.ν.support (oracle A)) (i : Families K)
  {s : Budget.Scale} {n m N : ℕ} {D' : ι → ι → ℝ} {a δ u C : ℝ}
  {y : Y → ι → ℝ} {z : Z → ι → ℝ}
  (B : Prepared s n m N a δ u (R i.1) C D' D.q y z)
  (H : Reference n D.A D.q D.order) (j k : Rows M → Fin m)

def rowJob (w : Rows M) :=
  P.program i w B H (Q.ticket i w) (j w) (k w)

abbrev Clock := BaseField.Deck (fun w => (rowJob A Q i B H j k w).T) D.leader

theorem clock [Nonempty α] : Nonempty (Clock A Q i B H j k) := by
  refine BaseField.make_deck _ (Classical.arbitrary α)
    (fun w => (rowJob A Q i B H j k w).segment.nodup) ?_ (leader_injective D)
  exact fun _ _ he _ hx hy => he (isolated (P.deck.bands _ i.1.isLt).positive i.2 hx hy)

variable (E : Clock A Q i B H j k)

theorem clock_sides {d : ℕ} (hd : 0 < d) (hu : u = R i.1 / d) :
    Sides A Q i E.left.side E.right.side (28 * mult (Fields ι Y Z) * d) := by
  have hn (w) := (rowJob A Q i B H j k w).segment.nodup
  refine ⟨E.left.anchored,?_,?_,E.nodupL hn,E.nodupR hn,?_,?_⟩
  · intro w e
    have hh := (rowJob A Q i B H j k w).T.bands.first
    refine Eq.trans ?_ (P.shores i w B H (Q.ticket i w) (j w) (k w)).1
    ext x
    rw [List.mem_toFinset,List.mem_toFinset,← (E.left.perm e w).mem_iff,hh]
    rfl
  · intro w e
    have hh := (rowJob A Q i B H j k w).T.bands.second
    refine Eq.trans ?_ (P.shores i w B H (Q.ticket i w) (j w) (k w)).2
    ext x
    rw [List.mem_toFinset,List.mem_toFinset,← (E.right.perm e w).mem_iff,hh]
    rfl
  · exact fun w => (Nat.cast_le.mpr (E.groupsL w)).trans
      ((rowJob A Q i B H j k w).groups hd hu)
  · exact fun w => (Nat.cast_le.mpr (E.groupsR w)).trans
      ((rowJob A Q i B H j k w).groups hd hu)

theorem clock_slot (g) (l : Fin (E.left.side.size g + 1))
    {v v' : ι} (hv : v ∈ E.left.side.tilesOf g l) (hv' : v' ∈ E.left.side.tilesOf g l) :
    let T := fields s (R i.1) N a δ u (j g.1) (k g.1) D.q y z
    signature N (midpoint a δ u) u D.q T v =
      signature N (midpoint a δ u) u D.q T v' := by
  obtain ⟨h,hl,hr⟩ := E.left_key g l hv hv'
  exact (P.signature_eq i g.1 B H (Q.ticket i g.1) (j g.1) (k g.1) hl).symm.trans
    (h.trans (P.signature_eq i g.1 B H (Q.ticket i g.1) (j g.1) (k g.1) hr))

theorem clock_start (w : Rows M) :
    let J := rowJob A Q i B H j k w
    Scene.Bands.start J.S (Parity.selected (R i.1) i.2 w D.q D.order)
      (priorAtoms D.A (R i.1) i.2 w D.q) = (windows A Q i).pre w :=
  P.start_eq i w B H (Q.ticket i w) (j w) (k w)

end
end SFM.Sparse.Parity.Plan
