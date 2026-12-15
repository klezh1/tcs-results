module
public import SFM.SparseScene
public import SFM.LiveProgressRecorded

/-!
# From a concrete live board to the pressure hypotheses

Only the equality of the signed signature on a moving tile remains
to be supplied by the pilot. The entire metric comparison and dyadic
subdivision charge are fixed by the public design.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset BaseField CenterUpdate Sparse.Parity PressureAssembly
open scoped Classical
noncomputable section

variable {V Ω σ κ α : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d A : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  (j : Entries V κ n) (i : R.Groups j)

omit [Fintype σ] [DecidableEq V] in
theorem padded : Function.Surjective (Sparse.Board.code P.Index
    (Option (Sparse.FieldIndex n (Fintype.card V)))) := by
  apply Sparse.Board.code_onto
  rw [Fintype.card_option,Sparse.fieldIndex_card]
  have hv := Nat.clog_mono_right 2 (Fintype.card_le_of_injective _ (lift P).injective)
  have hv' : Nat.clog 2 (Fintype.card P.Index) ≤ Sparse.levels (Fintype.card V) :=
    hv.trans (Nat.le_succ _)
  exact hv'.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 256)).trans
      ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_succ _))))

theorem prepared (S : Sparse.Subdivision s A)
    (hc : 2 * Boost.distortion (Fintype.card V) ≤ s.p 1) :
    Sparse.Board.Prepared s n (R.phaseCount j i) (24*n^2*A)
      (Sparse.origin (n^2) (R.height j i)) (meshSize d / A)
      (R.height j i / A) (R.height j i) (2 * Boost.distortion (Fintype.card V))
      (boosted P k (s.p (-14912000))) P.layout.q (R.fresh P j) (R.both P) :=
  ⟨R.board P j i S,R.payment P hc,(S.pitch (R.sparseBands P j i).positive.le).1,
    (S.pitch (R.sparseBands P j i).positive.le).2,R.height_bound j i,fun t => by
      convert padded (n:=n) P using 2⟩

def signed (A : ℕ) (x t : Fin (R.phaseCount j i)) :=
  let N := 24*n^2*A
  let a := Sparse.origin (n^2) (R.height j i)
  let δ := meshSize d / A
  let u := R.height j i / A
  BaseField.Slots.signature N (Sparse.midpoint a δ u) u P.layout.q
    (Sparse.Board.fields s (R.height j i) N a δ u x t P.layout.q (R.fresh P j) (R.both P))

variable {γ : Type}
  {L : Side α P.Index (Rows (n^2)) γ}

def grouped (A : ℕ) (L : Side α P.Index (Rows (n^2)) γ) : Prop :=
  ∀ w, ∃ x t : Fin (R.phaseCount j i), ∀ m, ∀ v ∈ L.tilesOf w m, ∀ v' ∈ L.tilesOf w m,
    R.signed P j i A x t v = R.signed P j i A x t v'

theorem grouped_slots (S : Sparse.Subdivision s A) (hg : R.grouped P j i A L) :
    R.Slots P j i (A:ℝ) L := by
  intro w m v hv v' hv'
  obtain ⟨x,t,h⟩ := hg w
  exact (R.board P j i S).slots x t (h m v hv v' hv')

end
end SFM.LiveProgress.Reset.Design
