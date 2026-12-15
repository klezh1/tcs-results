module
public import SFM.SparseBatchSize
public import SFM.SparseElection

/-!
# Simultaneous public elections over all rows

The alphabet is fixed for the entire design. Reading a masked
strip is necessary only at a potentially occupied support. Every
later extension preserving the original observations can reuse
the same election and its coded word.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate Sparse Sparse.Parity BaseField Widths
open Kernels FiniteMenu FiniteMenu.Catalogue FiniteMenu.Parameters
open scoped Classical
noncomputable section

variable {V Ω σ κ α β : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d b : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  [LinearOrder β] {r : α ↪ β} (A : Frame P.layout r (scale P k) Ω)
  (Y : R.Plans P) (S : Sparse.Subdivision s b) (M : Global n)
  (proj : Finset P.Index → Addr n) (l : List (Addr n))

abbrev Elections := ∀ (j : Entries V κ n) (i : R.Groups j) (w : Rows (n^2)),
  (Y j).Election i w (shifts (R.board P j i S).fresh.phases) M proj l

def Eligible (E : R.Elections P Y S M proj l) :=
  ∀ o ∈ A.ν.support, ∀ j i w, (E j i w).Valid (oracle_submodular A o)

def PaidStrips :=
  ∀ (j : Entries V κ n) (i : R.Groups j),
    ∀ w ∈ occupied (activeSet (H.G.outside j.1) (lift P))
      P.layout.q (R.height j i) (n^2) i.2, (Y j).addresses i w proj ⊆ l.toFinset

include P in
theorem ticks_bound (hM : M.Sized) (j : Entries V κ n) (i : R.Groups j) :
    4 * R.stripTicks j i ≤ M.bound ∧ Plan.cutoff (R.stripTicks j i) ≤ M.bound := by
  have h₁ : 2 ≤ refinement d := le_trans (by decide : 2 ≤ 16)
    (Nat.le_mul_of_pos_right _ (pow_pos (Repair.Dyadic.size_pos d) _))
  have h₂ : 8 * R.stripTicks j i ≤ M.bound := by
    apply le_trans _ (R.count_bound P j i hM)
    rw [phaseCount]
    exact le_trans (by ring_nf; exact le_rfl :
        8 * R.stripTicks j i ≤ 4*R.stripTicks j i*2)
      (Nat.mul_le_mul_left _ h₁)
  exact ⟨by omega,(Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n:=8*R.stripTicks j i)).le).trans h₂⟩

theorem elections (hM : M.Sized) (hpaid : R.PaidStrips P Y proj l) :
    ∃ launch : Menu.Signs M.I → R.Elections P Y S M proj l,
      ∀ (x : Addr n → ℝ) (off : ℝ) {f : Finset P.Index → ℝ} (hf : IsSubmodular f),
        f = (fun B => x (proj B)-off) →
        ∀ j i w, (launch (observe M.target x l) j i w).Valid hf := by
  have hv (j : Entries V κ n) (i : R.Groups j) :
      (shifts (R.board P j i S).fresh.phases).support.card ≤ M.bound := by
    rw [shifts,card_univ,Fintype.card_fin]
    exact R.count_bound P j i hM
  choose fire ready using fun j i w => (Y j).election i w
    (shifts (R.board P j i S).fresh.phases) M proj l
    (R.ticks_bound P M hM j i).1 (R.ticks_bound P M hM j i).2 (hv j i) (hpaid j i w)
  exact ⟨fun v j i w => fire j i w v,fun x off _ hf he j i w => ready j i w x off hf he⟩

theorem elect (hM : M.Sized) (hpaid : R.PaidStrips P Y proj l)
    {z : Ω → Addr n → ℝ} (v : Reply A.ν z M.target l)
    (ht : ∀ o ∈ A.ν.support, ∃ off, oracle A o = (fun B => z o (proj B)-off)) :
    ∃ E, R.Eligible P A Y S M proj l E := by
  obtain ⟨fire,ready⟩ := R.elections P Y S M proj l hM hpaid
  refine ⟨fire v.signs,fun o ho => ?_⟩
  obtain ⟨off,he⟩ := ht o ho
  rw [v.same o ho]
  exact ready _ off (oracle_submodular A o) he

end
end SFM.LiveProgress.Reset.Design

