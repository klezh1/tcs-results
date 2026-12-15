module

public import SFM.RestrictionAuditPreMenu
public import SFM.RestrictionAuditSignedOffer
public import SFM.PriceTransportSource
public import SFM.InternalPriceReceipts

/-!
# The registered signed experiment as a paid candidate

The call and word budgets hold before removing any row. The prior
law is the ordinary one at the current node, and the sampler's
numerical meaning is needed only on the retained posterior.
-/

@[expose] public section
namespace SFM.PriceTransport.Register.Paid
open Finset Slab SlabSlack MeasuredSample RestrictionAudit FiniteMenu Prior Prior.Control
open Kernels Movement RelativeGain
open scoped Classical
noncomputable section

variable {n m t T : ℕ} {s : Budget.Scale} {H : Ground n → Type}
    {α β σ J Ω : Type} [Fintype α] [Fintype σ] [DecidableEq α] [LinearOrder β]
    {U : Finset (Finset (Fin t))} {D : Layout α ↥U σ} {r : α ↪ β} {c : Slab.Scale ↥U}
    {F : Family D r c Ω J}
    {P : Global n} {x : Ω → {f : SetAt n → ℝ // IsSubmodular f}}
    {u : Node T Ω H} (A : Paid s n m (fun o => (x o).val) u.paid F)

theorem queries (hn : s.n = n) : A.q ≤ n :=
  Nat.cast_le.mp (A.calls.trans ((s.mono (by decide : (1:ℤ) ≤ 32000000)).trans_eq
    (s.unit.trans hn)))

theorem length (hn : s.n = n) : A.q + A.b + 1 ≤ n^50 := by
  have hl := Sparse.SceneScale.large hn
  have hw : n+1 ≤ n^49 := by
    have h₁ := Nat.mul_le_mul_left n (show 2 ≤ n by omega)
    have h₂ := Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 2 ≤ 49)
    rw [sq] at h₂
    omega
  have h₃ := Nat.mul_le_mul_left (n^49) (show 2 ≤ n by omega)
  rw [show (50 : ℕ) = 49+1 by rfl,pow_succ]
  have hq := A.queries hn
  have hb := A.bits
  omega

theorem charge : ((max 1 A.q : ℕ) : ℝ) ≤ s.p 1 := by
  rw [Nat.cast_max,Nat.cast_one]
  exact max_le (s.pzero.ge.trans (s.mono (by decide))) A.calls

theorem allowance_cap : ((max 1 A.q : ℕ) : ℝ) ≤ s.n^2 :=
  A.charge.trans (((s.mono (by decide : (1:ℤ) ≤ 32000000)).trans_eq s.unit).trans
    (le_self_pow₀ s.one_le (by decide)))

theorem physical (hn : s.n = n) (hm : m ≤ n) (ht : t ≤ n) (hP : P.Ready)
    (z : Menu.Signs P.I) (hz : ∀ i ∈ F.ν.support, observe P.target (x i).val u.paid = z) :
    Nonempty (Signed.Reader F.ν x (fun o => (x o).val) u.paid A.d
      P.aggregate P.target A.q A.b) :=
  Signed.Stock.family_reader (pool n) n (n^49) P A.timed
    (m := m) (s := t) (U := U) A.stock hm ht (A.queries hn) A.bits hP.signed z hz

end
end SFM.PriceTransport.Register.Paid
