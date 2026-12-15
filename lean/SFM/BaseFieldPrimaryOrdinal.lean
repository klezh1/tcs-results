module

public import SFM.BaseFieldChartMirror
public import SFM.FilterPrimarySegment

/-!
# Canonical labels of a primary comparison block

The signed threshold masks depend only on the rounded primary value
at their starting height. Equality of the two augmented score arrays
therefore implies equality of both masks, not merely their masses.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate BaseField BaseField.Windows FilterMesh FilterPilot InformationCost Repair
open scoped Classical
noncomputable section

variable {V Ω σ κ α : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d A : ℕ} {k : κ}
  [Fintype α] [DecidableEq α]
  (R : Design H k n d) (P : H.Active α) (v : Direction (Fintype.card V) d)
  {j : ℤ} (x : Region (width v) j P.layout.q) (hA : 0 < A) (t : ℝ × Fin (phases d))

abbrev lengthAt {N d : ℕ} (v : Direction N d) (j : ℤ) :=
  (block P.layout (width v) j).length

def enumeration {N d : ℕ} (v : Direction N d) (j : ℤ) :
    Fin (lengthAt P v j) ≃ Region (width v) j P.layout.q :=
  Port.windowEquiv (width v) j P.layout.q P.layout.order P.all P.order_nodup

def localPort {N d : ℕ} (v : Direction N d) {j : ℤ} (x : Region (width v) j P.layout.q) :
    Port (Fin (lengthAt P v j)) α P.Index :=
  Port.window P.layout.A (width v) j P.layout.q P.layout.order P.all P.order_nodup x

omit [Fintype σ] [DecidableEq V] in
theorem local_order : (List.finRange (lengthAt P v j)).map (localPort P v x).e =
    block P.layout (width v) j :=
  Port.window_map P.layout.A (width v) j P.layout.q P.layout.order P.all P.order_nodup x

omit [Fintype σ] [DecidableEq V] in
theorem local_free (i : Fin (lengthAt P v j)) :
    Disjoint (localPort P v x).pre ((localPort P v x).atom ((localPort P v x).e i)) :=
  Port.window_free P.layout.A (width v) j P.layout.q P.layout.order P.all P.order_nodup x
    P.members_disjoint i

theorem local_label (i : Fin (lengthAt P v j)) :
    enumeration P v j i = (R.primaryScene P v x hA t).label ((localPort P v x).e i) := by
  apply Subtype.ext
  exact (assign_val P.layout x ((block P.layout _ _).get_mem i)).symm

variable {H' : Current s V Ω σ κ} {k' : κ} {β : Type} [Fintype β] [DecidableEq β]
    (R' : Design H' k' n d) (P' : H'.Active β)

theorem pull_eq (i : P.Index) (i' : P'.Index)
    (hz : ∀ w, R.both P w i = R'.both P' w i') :
    pull R.bank (plateau d) (lift P) v i = pull R'.bank (plateau d) (lift P') v i' := by
  let ε := plateau d
  let ζ := Dyadic.unit d
  let a := (R.bank v.1).raw v.2.1 (lift P i)
  let b := (R'.bank v.1).raw v.2.1 (lift P' i')
  have ha : 0 ≤ a ∧ a ≤ span ζ v.1.val :=
    (R.bank v.1).raw_range (span_pos (Dyadic.unit_pos _) _).le _ _
  have hb : 0 ≤ b ∧ b ≤ span ζ v.1.val :=
    (R'.bank v.1).raw_range (span_pos (Dyadic.unit_pos _) _).le _ _
  have he (l : ℕ) (hl : l ≤ v.1.val) :
      folded ε ζ v.1.val a l = folded ε ζ v.1.val b l := by
    induction l with
    | zero =>
      rw [folded_start,folded_start]
      exact hz (.inl (some (v.1,v.2.1)))
    | succ l ih =>
      have ht := Nat.le_of_succ_le hl
      rw [folded_next (plateau_pos _).le (plateau_lt _) (Dyadic.unit_pos _) ha.1 ha.2 ht,
        folded_next (plateau_pos _).le (plateau_lt _) (Dyadic.unit_pos _) hb.1 hb.2 ht,
        BaseField.offset,BaseField.offset,ih ht]
  exact congrArg (fun y => y - span ζ (v.1.val - v.2.2.val) / 2)
    (he _ (Nat.le_of_lt_succ v.2.2.isLt))

end
end SFM.LiveProgress.Reset.Design
