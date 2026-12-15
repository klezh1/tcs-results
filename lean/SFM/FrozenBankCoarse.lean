module

public import SFM.FrozenBankOrdinal
public import SFM.FrozenBankMarked
public import SFM.RepairLossCoarse

/-!
# Reading coarse sparse comparisons between marked labels

Between two marks the original order is already sorted by key. Its
invoice may use the two cut families directly, without the fine
row's stored comparisons.
-/

@[expose] public section
namespace SFM.Sparse.Board.Job
open Finset BaseField FiniteMenu FiniteMenu.Catalogue InformationCost Repair
open scoped Classical
noncomputable section

variable {ι Y Z V : Type} [Fintype ι] [Fintype Y] [Fintype Z] [Nonempty Z] [DecidableEq V]
    {s : Budget.Scale} {n b d k : ℕ} {u r C : ℝ} {D : ι → ι → ℝ} {q : ι → ℝ}
    {A : ι → Finset V} {pre : Finset V} {L : List ι}
    (J : Job Y Z s n r u C D q A pre L) (proj : Finset V → Addr n)
    (G : Global n)
    {B δ : Type} [DecidableEq B] [Fintype δ] [DecidableEq δ]
    {P : Port B V ι} {R : Scene B B δ (Fields ι Y Z)} {l : List B}

theorem coarse_mirror (M : P.Mirror R J.S) (hpre : P.pre = pre) (hlist : l.map P.e = L)
    (hs : R.Segment ∅ l) (χ : Finset B)
    (hdp : ∀ f, IsSubmodular f → R.Drop f ∅ l (R.sorted l))
    (hk : ∀ v : List B, (∃ x y, l = x ++ v ++ y) → (∀ i ∈ v, i ∉ χ) →
      v.Pairwise (fun i j => R.key j ≤ R.key i))
    (h : Large s n)
    (S : Subdivision s b) (hd : Dyadic.Good s d)
    (hN : R.N = 24*n^2*b) (hr : r = 4*(k:ℝ)*Dyadic.unit d)
    (hh : r ≤ 8) (hu : u = r/b) (hz : Fintype.card (Fields ι Y Z) ≤ InformationCost.pool n)
    (ht : Schedule.Fits J.T.acts G) {paid : List (Addr n)}
    (hp : (R.coarseCuts ∅ χ l).image (proj ∘ P.side) ⊆ paid.toFinset)
    (ha : J.S.corners pre L proj ⊆ paid.toFinset) :
    ∃ reads, J.ProxyReceipt b proj G reads ∧ reads ⊆ paid := by
  have heq := M.h.trans J.height
  have hv : R.u = R.h/b := M.u.trans (J.pitch.trans (hu.trans (by rw [heq])))
  obtain ⟨e,N,hv',he,hn⟩ := R.priority_menu l h ht.sized S hd hN (heq.trans hr)
    (heq.trans_le hh) hv hz
  obtain ⟨I,hI,hb⟩ := R.coarse_invoice ∅ χ l hs hdp hk hv'
  have hratio : R.h / R.u ≤ s.p 65 := by
    rw [hv,div_div_eq_mul_div,mul_comm,mul_div_cancel_right₀ _
      (R.tracks.positive.trans_le R.pitch).ne']
    exact S.upper.trans (s.mono (by decide))
  have hc : Scene.touches χ l ≤ n :=
    (List.length_filter_le _ _).trans (hs.size.trans_eq (M.n.trans J.size))
  have hm := Scene.proxy_length_marks h ht.sized hz hratio hc
  have hf := ht.sized.period h hd (J.height.trans hr) (J.height.trans_le hh)
  refine ⟨_,J.mirror_receipt b proj G I hI hm he hn hf hu ht S.positive M hpre hlist,?_⟩
  intro a hi
  rcases List.mem_append.mp hi with hi|hi
  · exact hb.projected P.side proj hp hi
  · exact List.mem_toFinset.mp (ha (mem_toList.mp hi))

end
end SFM.Sparse.Board.Job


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

theorem coarse_ready (χ : Finset (Fin (L₀).length))
    (hk : ∀ v : List (Fin (L₀).length), (∃ x y, List.finRange (L₀).length = x ++ v ++ y) →
      (∀ i ∈ v, i ∉ χ) → v.Pairwise (fun i j => (O).scene.key j ≤ (O).scene.key i))
    (hl : Large s n) (S : Subdivision s c) (hd : Dyadic.Good s d)
    (hN : N = 24*n^2*c) (hr : R i.1 = 4*(t:ℝ)*Dyadic.unit d)
    (hh : R i.1 ≤ 8) (hu : u = R i.1 / c)
    (hz : Fintype.card (Fields ι Y Z) ≤ InformationCost.pool n)
    (ht : Schedule.Fits (J₀).T.acts G) {paid : List (Addr n)}
    (hp : (O).coarseReads W₀ proj χ ⊆ paid.toFinset)
    (ha : (J₀).S.corners P₀ L₀ proj ⊆ paid.toFinset) :
    ∃ reads, (J₀).ProxyReceipt c proj G reads ∧ reads ⊆ paid :=
  (J₀).coarse_mirror proj G (P.ordinal_mirror i w B H x j k v) rfl
    (Port.window_map A _ _ q L H.all H.nodup v) (O).segment χ (O).built.drop hk
    hl S hd hN hr hh hu hz ht hp ha

end
end SFM.Sparse.Parity.Plan


