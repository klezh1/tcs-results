module

public import SFM.FrozenBankReceipt
public import SFM.BaseFieldMirrorReceipt

/-!
# Recovering a sparse receipt from the ordinal prefixes

No equality between two choices of a partition into ties is needed.
The ordinal invoice sandwiches a physical loss by the residual, and
its endpoints are projected through the same port as the comparisons.
-/

@[expose] public section
namespace SFM.BaseField.Invoice
open Finset FiniteMenu.Catalogue
noncomputable section

theorem Backed.projected {B V : Type} [DecidableEq V] {n m d N : ℕ} {I : Invoice B m d N}
    {S : Finset (Finset B)} (hi : I.Backed S) (f : Finset B → Finset V)
    (proj : Finset V → Addr n) {paid : List (Addr n)}
    (hp : S.image (proj ∘ f) ⊆ paid.toFinset) :
    (I.map f).reads proj ⊆ paid := by
  have ht : (I.map f).Backed (S.image f) :=
    fun i => ⟨mem_image_of_mem _ (hi i).1,mem_image_of_mem _ (hi i).2⟩
  exact ht.paid proj (by rw [image_image]; exact hp)

end
end SFM.BaseField.Invoice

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

theorem mirror_ready (M : P.Mirror R J.S) (hpre : P.pre = pre) (hlist : l.map P.e = L)
    (hs : R.Segment ∅ l) (ho : R.Ordered l) (h : Large s n)
    (S : Subdivision s b) (hd : Dyadic.Good s d)
    (hN : R.N = 24*n^2*b) (hr : r = 4*(k:ℝ)*Dyadic.unit d)
    (hh : r ≤ 8) (hu : u = r/b) (hz : Fintype.card (Fields ι Y Z) ≤ InformationCost.pool n)
    (ht : Schedule.Fits J.T.acts G) {paid : List (Addr n)}
    (hp : (R.proxyCuts ∅ l).image (proj ∘ P.side) ⊆ paid.toFinset)
    (ha : J.S.corners pre L proj ⊆ paid.toFinset) :
    ∃ reads, J.ProxyReceipt b proj G reads ∧ reads ⊆ paid := by
  have heq := M.h.trans J.height
  have hv : R.u = R.h/b := M.u.trans (J.pitch.trans (hu.trans (by rw [heq])))
  obtain ⟨e,N,hv',he,hn⟩ := R.priority_menu l h ht.sized S hd hN (heq.trans hr)
    (heq.trans_le hh) hv hz
  obtain ⟨I,hI,hb⟩ := R.proxy_invoice ∅ ho hv'
  have hratio : R.h / R.u ≤ s.p 65 := by
    rw [hv,div_div_eq_mul_div,mul_comm,mul_div_cancel_right₀ _
      (R.tracks.positive.trans_le R.pitch).ne']
    exact S.upper.trans (s.mono (by decide))
  have hm := Scene.proxy_length h ht.sized (M.n.trans J.size) hs hz hratio
  have hf := ht.sized.period h hd (J.height.trans hr) (J.height.trans_le hh)
  refine ⟨_,J.mirror_receipt b proj G I ?_ hm he hn hf hu ht S.positive M hpre hlist,?_⟩
  · intro f hf
    rw [hI]
    exact Scene.proxy_bounds hs ho hf
  · intro a hi
    rcases List.mem_append.mp hi with hi|hi
    · exact hb.projected P.side proj hp hi
    · exact List.mem_toFinset.mp (ha (mem_toList.mp hi))

end
end SFM.Sparse.Board.Job

