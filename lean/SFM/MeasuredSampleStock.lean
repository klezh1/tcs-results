module

public import SFM.MeasuredSampleLaw

/-!
# One observation stock for all absolute pilots

The reference order may take values in any linear order. Its consecutive
ranks form a finite index set. Choose one menu and signal allowance
covering all those ranks before the prior or the public history is fixed.
A bounded range of pilot parameters can be included in the same stock.
-/

@[expose] public section
namespace SFM.MeasuredSample.Pilot

open Finset SampleGrid Bucket
open scoped Classical
noncomputable section

abbrev Order (α : Type) [Fintype α] := α ↪ Fin (Fintype.card α)

variable {α δ : Type} [Fintype α] [LinearOrder δ] {L R k J : ℕ}

def order (s : α ↪ δ) : Order α where
  toFun i := ⟨index s i, index_bound s i⟩
  inj' _ _ h := (tieRank s).injective (congrArg (fun z : Fin (Fintype.card α) => z.val) h)

theorem order_lt (s : α ↪ δ) (i j : α) : order s i < order s j ↔ s i < s j := by
  refine ⟨fun h => ?_, index_strict s⟩
  by_contra! he
  rcases he.eq_or_lt with e | e
  · rw [s.injective e] at h
    exact h.false
  · exact h.not_ge (index_strict s e).le

theorem order_rank (s : α ↪ δ) : tieRank (order s) = tieRank s := by
  ext i
  change index (order s) i = index s i
  rw [index, index]
  congr 1
  ext j
  simp [order_lt]

variable [DecidableEq α]

theorem pilot_order (s : α ↪ δ) (L R k J : ℕ) :
    Bucket.pilot (order s) L R k J = Bucket.pilot s L R k J := by
  rw [Bucket.pilot, Bucket.pilot, order_rank]

def Covers (α : Type) [Fintype α] [DecidableEq α] (L R k J : ℕ) (c : Forms α × ℕ) :=
  Fintype.card α ≤ 2^L → ∀ s : Order α,
    Implements [] (pilotCost L R k J) c.2 (report α (Mark α))
      (fun f g => Program.mean f g (Bucket.pilot s L R k J)) c.1

theorem exists_cover (α : Type) [Fintype α] [DecidableEq α] (L R k J : ℕ) :
    ∃ c, Covers α L R k J c := by
  by_cases hsize : Fintype.card α ≤ 2^L
  · obtain ⟨F,b,hF⟩ := Compiles.family
      (v := fun s : Order α => fun f g => Program.mean f g (Bucket.pilot s L R k J))
      (fun s => Compiles.pilot (h := []) s hsize R k J)
    exact ⟨(F,b), fun _ => hF⟩
  · exact ⟨(∅,0), fun h => False.elim (hsize h)⟩

def stock (α : Type) [Fintype α] [DecidableEq α] (L R k J : ℕ) :=
  Guard.forms (exists_cover α L R k J).choose.1

def signals (α : Type) [Fintype α] [DecidableEq α] (L R k J : ℕ) :=
  (exists_cover α L R k J).choose.2

/-- All sign and ratio requests of the pilot come from the same menu,
and its signal allowance is uniform over all reference orders. -/
theorem available (s : α ↪ δ) (hsize : Fintype.card α ≤ 2^L)
    {G : Forms α} (hG : stock α L R k J ⊆ G) (l : History α) :
    ∃ a : Strategy G (report α (Mark α)) l (pilotCost L R k J) (signals α L R k J),
      Law a s L R k J := by
  unfold Law
  rw [← pilot_order s]
  exact ((exists_cover α L R k J).choose_spec hsize (order s)).realizes G hG l (List.nil_subset _)

abbrev Parameters (L R k J : ℕ) := Fin (L+1) × Fin (R+1) × Fin (k+1) × Fin (J+1)

def pool (α : Type) [Fintype α] [DecidableEq α] (L R k J : ℕ) :=
  univ.biUnion fun z : Parameters L R k J => stock α z.1 z.2.1 z.2.2.1 z.2.2.2

def signalCap (α : Type) [Fintype α] [DecidableEq α] (L R k J : ℕ) :=
  univ.sup fun z : Parameters L R k J => signals α z.1 z.2.1 z.2.2.1 z.2.2.2

variable {L' R' k' J' : ℕ}

private def key (hl : L' ≤ L) (hr : R' ≤ R) (hk : k' ≤ k) (hj : J' ≤ J) :
    Parameters L R k J :=
  (⟨L',Nat.lt_succ_of_le hl⟩, ⟨R',Nat.lt_succ_of_le hr⟩,
   ⟨k',Nat.lt_succ_of_le hk⟩, ⟨J',Nat.lt_succ_of_le hj⟩)

theorem stock_le_pool (hl : L' ≤ L) (hr : R' ≤ R) (hk : k' ≤ k) (hj : J' ≤ J) :
    stock α L' R' k' J' ⊆ pool α L R k J :=
  fun _ h => mem_biUnion.mpr ⟨key hl hr hk hj, mem_univ _, h⟩

theorem signals_le_cap (hl : L' ≤ L) (hr : R' ≤ R) (hk : k' ≤ k) (hj : J' ≤ J) :
    signals α L' R' k' J' ≤ signalCap α L R k J :=
  le_sup (f := fun z : Parameters L R k J => signals α z.1 z.2.1 z.2.2.1 z.2.2.2)
    (mem_univ (key hl hr hk hj))

end
end SFM.MeasuredSample.Pilot
