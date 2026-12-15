module

public import SFM.BaseFieldProxy

/-!
# A blank comparison row costs no readings

The zero score needs neither a dyadic invoice nor any corner queries.
The proof uses only the empty ordered list and the design's empty case.
-/

@[expose] public section
namespace SFM.Sparse
open Finset BaseField FiniteMenu FiniteMenu.Catalogue
open scoped Classical
noncomputable section

namespace Board.Job
variable {ι Y Z V : Type} [Fintype ι] [Fintype Y] [Fintype Z] [DecidableEq V]
    {s : Budget.Scale} {n : ℕ} {u r C : ℝ} {D : ι → ι → ℝ} {q : ι → ℝ}
    {A : ι → Finset V} {pre : Finset V} {L : List ι}
    (J : Job Y Z s n r u C D q A pre L) (d : ℕ) (proj : Finset V → Addr n)
    (G : Global n)

theorem no_acts (hl : L = []) : J.T.acts = [] := by
  apply J.built.empty
  subst L
  rfl

theorem proxy_empty [Nonempty Z] (hd : 0 < d) (hu : u = r / d) (hl : L = []) :
    J.ProxyReceipt d proj G [] := by
  subst L
  have ha := J.no_acts rfl
  have hc : J.T.collection = [] := by
    simp only [Scene.Design.acts,Scene.Design.initial,List.map_eq_nil_iff,
      List.append_eq_nil_iff] at ha
    exact ha.2.1
  have he : J.S.sorted [] = [] := (J.S.sorted_perm []).nil_eq.symm
  intro paid _ t _
  refine ⟨fun _ => 0,?_,?_⟩
  · have hz := G.sums_in (G.measured_sums G.zero_in)
    exact ⟨const 0,const 0,hz,hz,const_supported _,const_supported _,by simp⟩
  intro f hf hg
  have hz : J.T.M f pre t + J.T.L f t / (d:ℝ)^2 = 0 := by
    simp [Scene.Design.M,Scene.Design.L,ha,hc,measuredBill,Scene.loss,he,Scene.gap,
      Folds.gap,Scene.localTable,PriceTransport.quotient,PriceTransport.expand,Interleave.cover]
  exact ⟨hz.le,hz.ge.trans (J.price hd hu hf hg)⟩

end Board.Job

namespace Parity.Plan
open Board
variable {ι Y Z V : Type} [Fintype ι] [DecidableEq ι] [Fintype Y] [Fintype Z] [Nonempty Z]
  [DecidableEq V] {K M b : ℕ} {q : ι → ℝ} {R : ℕ → ℝ} {h : ℕ → ℕ}
  {U : Finset ι} {φ : ℕ → ι → ℝ} {ζ ε : ℝ}
  (P : Plan q φ K M h R ζ U ε b) (i : Families K) (w : Rows M)
  {s : Budget.Scale} {n m N : ℕ} {D : ι → ι → ℝ} {a δ u C : ℝ}
  {y : Y → ι → ℝ} {z : Z → ι → ℝ} {A : ι → Finset V} {L : List ι}
  (B : Prepared s n m N a δ u (R i.1) C D q y z)
  (H : Reference n A q L) (x : P.Ticket i w) (j k : Fin m)

theorem proxy_blank (d : ℕ) (proj : Finset V → Addr n) (G : Global n)
    (hd : 0 < d) (hu : u = R i.1 / d) (hv : ¬Nonempty (Region (R i.1) i.2 w q)) :
    let J := P.program i w B H x j k
    J.T.acts = [] ∧ J.ProxyReceipt d proj G [] := by
  intro J
  have he := Prepared.no_atoms hv L
  exact ⟨J.no_acts he,J.proxy_empty d proj G hd hu he⟩

end Parity.Plan
end
end SFM.Sparse
