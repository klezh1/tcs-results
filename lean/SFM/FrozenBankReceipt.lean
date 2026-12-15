module

public import SFM.FrozenBankProxy
public import SFM.EpochCountsPriority
public import SFM.BaseFieldProxyReceipt
public import SFM.RepairLossInvoice

/-!
# A proxy receipt from the observed cuts and corners

The priority coefficients and the invoice length use the same menu.
The fixed reads can be recovered from the existing paid list.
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

theorem proxy_ready (h : Large s n) (S : Subdivision s b) (hd : Dyadic.Good s d)
    (hN : J.S.N = 24*n^2*b) (hr : r = 4*(k:ℝ)*Dyadic.unit d)
    (hh : r ≤ 8) (hu : u = r/b) (hz : Fintype.card (Fields ι Y Z) ≤ InformationCost.pool n)
    (ht : Schedule.Fits J.T.acts G) {paid : List (Addr n)}
    (hp : (J.S.proxyCuts pre L).image proj ⊆ paid.toFinset)
    (ha : J.S.corners pre L proj ⊆ paid.toFinset) :
    ∃ reads, J.ProxyReceipt b proj G reads ∧ reads ⊆ paid := by
  have hv : J.S.u = J.S.h/b := J.pitch.trans (hu.trans (by rw [J.height]))
  have hr' := J.height.trans hr
  have hh' := J.height.trans_le hh
  obtain ⟨e,N,hv',he,hn⟩ := J.S.priority_menu L h ht.sized S hd hN hr' hh' hv hz
  obtain ⟨I,hI,hb⟩ := J.S.proxy_invoice pre J.ordered hv'
  have hratio : J.S.h / J.S.u ≤ s.p 65 := by
    rw [hv,div_div_eq_mul_div,mul_comm,mul_div_cancel_right₀ _
      (J.S.tracks.positive.trans_le J.S.pitch).ne']
    exact S.upper.trans (s.mono (by decide))
  have hm := Scene.proxy_length h ht.sized J.size J.segment hz hratio
  refine ⟨_,J.proxy_receipt b proj G I hI hm he hn (ht.sized.period h hd hr' hh') hu ht
    S.positive,?_⟩
  intro a hi
  rcases List.mem_append.mp hi with hi|hi
  · exact hb.paid proj hp hi
  · exact List.mem_toFinset.mp (ha (mem_toList.mp hi))

end
end SFM.Sparse.Board.Job

