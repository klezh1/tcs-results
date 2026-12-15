module

public import SFM.FrozenBankMirror
public import SFM.SparseCanonProgram
public import SFM.BaseFieldProxyEmpty

/-!
# Reading an occupied sparse trial from the local priority prefixes
-/

@[expose] public section
namespace SFM.Sparse.Parity.Plan
open Finset BaseField Board Repair FiniteMenu FiniteMenu.Catalogue InformationCost
open scoped Classical
noncomputable section

variable {ι Y Z V : Type} [Fintype ι] [DecidableEq ι] [Fintype Y] [Fintype Z] [Nonempty Z]
  [DecidableEq V] {K M b : ℕ} {q : ι → ℝ} {R : ℕ → ℝ} {h : ℕ → ℕ}
  {U : Finset ι} {φ : ℕ → ι → ℝ} {ζ ε : ℝ}
  (P : Plan q φ K M h R ζ U ε b) (i : Families K) (w : Rows M)
  {s : Budget.Scale} {n m N d c t : ℕ} {D : ι → ι → ℝ} {a δ u C : ℝ}
  {y : Y → ι → ℝ} {z : Z → ι → ℝ} {A : ι → Finset V} {L : List ι}
  (B : Prepared s n m N a δ u (R i.1) C D q y z)
  (H : Reference n A q L) (x : P.Ticket i w) (j k : Fin m)
  (v : Region (R i.1) i.2 w q) (proj : Finset V → Addr n) (G : Global n)

local notation "O" => P.ordinal i w B H x j k
local notation "J₀" => P.program i w B H x j k
local notation "u₀" => R (Fin.val (Prod.fst i))
local notation "L₀" => Parity.selected u₀ (Prod.snd i) w q L
local notation "P₀" => priorAtoms A u₀ (Prod.snd i) w q
local notation "W₀" => Port.window A u₀ (number (Prod.snd i) w) q L H.all H.nodup v

def ordinal_mirror : (W₀).Mirror (O).scene (J₀).S := by
  have hv : Nonempty (Region (R i.1) i.2 w q) := ⟨v⟩
  rw [program,dite_eq_left hv]
  exact B.mirror H.all H.nodup H.sorted H.size i.2 w j k (P.negativeMask i w x)
    (P.positiveMask i w x) A H.disjoint (Classical.choice hv)

theorem ordinal_ready (hl : Large s n) (S : Subdivision s c) (hd : Dyadic.Good s d)
    (hN : N = 24*n^2*c) (hr : R i.1 = 4*(t:ℝ)*Dyadic.unit d)
    (hh : R i.1 ≤ 8) (hu : u = R i.1 / c)
    (hz : Fintype.card (Fields ι Y Z) ≤ InformationCost.pool n)
    (ht : Schedule.Fits (J₀).T.acts G) {paid : List (Addr n)}
    (hp : ((O).scene.proxyCuts ∅ (List.finRange (L₀).length)).image (proj ∘ (W₀).side)
      ⊆ paid.toFinset)
    (ha : (J₀).S.corners P₀ L₀ proj ⊆ paid.toFinset) :
    ∃ reads, (J₀).ProxyReceipt c proj G reads ∧ reads ⊆ paid :=
  (J₀).mirror_ready proj G (P.ordinal_mirror i w B H x j k v) rfl
    (Port.window_map A _ _ q L H.all H.nodup v) (O).segment (O).order
    hl S hd hN hr hh hu hz ht hp ha

end
end SFM.Sparse.Parity.Plan

