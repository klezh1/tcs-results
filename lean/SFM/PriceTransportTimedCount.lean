module

public import SFM.PriceTransportTimedChoice
public import SFM.PriceTransportCountPolicy

/-!
# Cost of ratio signals in the strict count correction

Bisection uses d+1 bits including the final zero-safe choice.
Each occupied count additionally contributes at most two.
-/

@[expose] public section
namespace SFM.PriceTransport
open Finset MeasuredSample
open scoped Classical
noncomputable section
namespace Bisect
variable {α Y : Type} {ι β : Type} [DecidableEq ι] [LinearOrder β]
  {U V : Finset ι} {w : ι → Table α → ℝ} {v : ι → Goal α Y} {z : Goal α Y}
  [Fintype α] {h : History α}
variable [DecidableEq α] {q m p : ℕ} {D : Decoder α Y}
    (r : ι ↪ β) (hn : ∀ f, IsSubmodular f → ∀ i, 0 ≤ w i f)
    (hv : ∀ i, Timed h q p D (v i)) (hz : Timed h q p D z)

include hn hv hz in
theorem timed (hr : Reader h r w m) (d : ℕ)
    (hu : Prefix r U) (hV : Prefix r V) (hs : U ⊆ V)
    (a : Measured h (fun f => ∑ i ∈ U, w i f))
    (b : Measured h (fun f => ∑ i ∈ V, w i f))
    (hc : (V \ U).card ≤ 2^d) :
    Timed h (q + d*m) (p+d+1) D (Choice.select (V \ U) w v z) := by
  induction d generalizing U V h with
  | zero =>
    simp only [pow_zero] at hc
    rw [zero_mul, Nat.add_zero]
    refine (Choice.timed (S := V \ U) (w := w) ?_ (fun f hf i _ => hn f hf i)
      (fun i _ => hv i) hz).mono le_rfl (by omega)
    intro i hi
    have he : V \ U = {i} := by
      exact eq_of_subset_of_card_le (singleton_subset_iff.mpr hi) (by simpa using hc) |>.symm
    simpa only [he,sum_singleton] using difference hs a b
  | succ d ih =>
    obtain ⟨B,hb,hub,hbv,hl,hr'⟩ := half r hu hV hs d hc
    obtain ⟨l,hℓ,hm⟩ := hr B hb
    have he := List.subset_append_right l h
    have ha := a.mono he
    have hc' := b.mono he
    have hu' := difference hub ha hm
    have ht := difference hs ha hc'
    have hv' := fun i => (hv i).extend he
    have hz' := hz.extend he
    have hread := hr.mono r he
    have h₁ := ih hv' hz' hread hu hb hub ha hm hl
    have h₂ := ih hv' hz' hread hb hV hbv hm hc' hr'
    obtain ⟨hd,heq⟩ := split_sets hub hbv
    have hp := (Timed.ratio hu' ht h₁ h₂).congr (w := Choice.select (V \ U) w v z)
      (fun f hf g => select_split hd heq f g (hn f hf))
    exact (timed_read l hp).mono (by rw [Nat.succ_mul]; omega) (by omega)

end Bisect

namespace CountMotion
variable {α ι β : Type} [Fintype α] [Fintype ι] [DecidableEq ι] [LinearOrder β]
  {r : ι ↪ β} {k site : ι → ℕ} {G : Table α → Table ι} {h : History α}
  (j : Journal h r site k G)
include j
variable [DecidableEq α] (hf : ∀ f, IsSubmodular f → IsSubmodular (G f))
    {d : ℕ} (hd : Fintype.card ι ≤ 2^d)
include hf hd

theorem Journal.timed_child (z : ℕ × Bool) :
    Timed h (3*d) (d+1) (discrete α (Mark ι)) (child r k G z) := by
  let v (i : ι) : Goal α (Mark ι) := fun _ g => g (some (i,z.2))
  have hv (i) : Timed h 0 0 (discrete α (Mark ι)) (v i) := Timed.fixed _ _ _ _
  have hz := Timed.fixed h 0 0 (none : Mark ι)
  have hn : ∀ f, IsSubmodular f → ∀ i, 0 ≤ weight r k G z i f :=
    fun f hi => weight_nonneg r k G (hf f hi) z
  have h0 : Measured h (fun f => ∑ i ∈ (∅ : Finset ι), weight r k G z i f) := by
    simpa only [sum_empty] using Measured.zero h
  have he := Bisect.timed r hn hv hz (j.reader z) d
    (fun _ hi => (notMem_empty _ hi).elim)
    (fun _ _ _ _ => mem_univ _) (empty_subset _) h0 (j.budget_measured z)
    (by simpa using hd)
  simp only [Nat.zero_add, sdiff_empty, Nat.mul_comm d 3] at he
  exact he

theorem Journal.timed : Timed h (3*d) (d+1+(names k).card) (discrete α (Mark ι)) (draw r k G) :=
  Choice.timed (fun z _ => j.budget_measured z)
    (fun f hsub z _ => budget_nonneg r k G (hf f hsub) z)
    (fun z _ => j.timed_child hf hd z) (Timed.fixed _ _ _ _)

end CountMotion
end
end SFM.PriceTransport
