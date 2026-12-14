module

public import JRP.Upper.Lov

/-!
Subadditivity of the integer Lovász extension, proved by inserting
one layer at a time. The resulting two-date bound allows the excess
over a cap to stay at the later date.
-/

@[expose] public section

namespace JRP.Upper
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- At threshold `j`, the part still to be inserted is precisely the set
of positive coordinates of `v` whose old height is at least `j`. -/
private theorem add_one_layer {f : Rate ι} (hf : OK f) (u v : Vec ι) :
    lov f (u + cap 1 v) ≤ lov f u + lov f (cap 1 v) := by
  let rest (j : ℕ) := (layer v 0).filter (fun i => j ≤ u i)
  have step (j : ℕ) :
      f (layer (u + cap 1 v) j) + f (rest (j+1)) ≤ f (layer u j) + f (rest j) := by
    have hu : layer (u + cap 1 v) j = layer u j ∪ rest j := by
      ext i
      simp only [mem_union, rest, mem_filter, mem_layer, Pi.add_apply, cap]
      omega
    have hi : rest (j+1) = layer u j ∩ rest j := by
      ext i
      simp only [mem_inter, rest, mem_filter, mem_layer]
      omega
    rw [hu, hi]
    exact hf.sub _ _
  have bound (n : ℕ) :
      (∑ j ∈ range n, f (layer (u + cap 1 v) j)) + f (rest n) ≤
      (∑ j ∈ range n, f (layer u j)) + f (rest 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, sum_range_succ]
      have := step n
      omega
  have hbase : lov f (cap 1 v) = f (rest 0) := by
    rw [lov_range hf (u := cap 1 v) (n := 1) (fun _ => min_le_left _ _), sum_range_one]
    congr 1
    ext i
    simp only [rest, mem_filter, mem_layer, cap]
    omega
  have hx (i : ι) : (u + cap 1 v) i ≤ height u + 1 :=
    Nat.add_le_add (le_height u i) (min_le_left _ _)
  have hu (i : ι) : u i ≤ height u + 1 := (le_height u i).trans (Nat.le_succ _)
  rw [lov_range hf hx, lov_range hf hu, hbase]
  exact (Nat.le_add_right ..).trans (bound _)

theorem lov_add {f : Rate ι} (hf : OK f) (u v : Vec ι) :
    lov f (u+v) ≤ lov f u + lov f v := by
  suffices ∀ n (w : Vec ι), (∀ i, w i ≤ n) → lov f (u+w) ≤ lov f u + lov f w from
    this _ v (le_height v)
  intro n
  induction n with
  | zero =>
    intro w hw
    have he : w = 0 := funext fun i => Nat.eq_zero_of_le_zero (hw i)
    rw [he, add_zero, lov_zero hf, add_zero]
  | succ n ih =>
    intro w hw
    have hx (i : ι) : excess 1 w i ≤ n := by
      specialize hw i
      unfold excess
      omega
    have he : excess 1 w + cap 1 w = w := by
      funext i
      simp only [Pi.add_apply, excess, cap]
      omega
    calc
      _ = lov f ((u + excess 1 w) + cap 1 w) := by rw [add_assoc, he]
      _ ≤ lov f (u + excess 1 w) + lov f (cap 1 w) := add_one_layer hf _ _
      _ ≤ lov f u + lov f (excess 1 w) + lov f (cap 1 w) := Nat.add_le_add_right (ih _ hx) _
      _ = _ := by rw [add_assoc, add_comm (lov f (excess 1 w)), lov_split hf]

theorem cap_pair {g : Series ι} (hg : Chrono g) {s t : ℕ} (hst : s ≤ t)
    {K : ℕ} {u : Vec ι} (hu : ∀ i, u i ≤ K) (v : Vec ι) :
    lov (g s) (cap K (u+v)) + lov (g t) (excess K (u+v)) ≤ lov (g s) u + lov (g t) v := by
  have hx (i : ι) : excess K (u+v) i ≤ v i := by
    specialize hu i
    simp only [excess, Pi.add_apply]
    omega
  have hi := lov_inc hg hst hx
  have ha := lov_add (hg.ok s) u v
  have hs := lov_split (hg.ok s) K (u+v)
  omega

theorem lov_many {α : Type} {f : Rate ι} (hf : OK f) (S : Finset α) (x : α → Vec ι) :
    lov f (∑ t ∈ S, x t) ≤ ∑ t ∈ S, lov f (x t) := by
  induction S using Finset.induction_on with
  | empty => simp [lov_zero hf]
  | @insert a S ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (lov_add hf _ _).trans (Nat.add_le_add_left ih _)

end
end JRP.Upper
