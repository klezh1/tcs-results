module

public import SFM.BaseFieldRunPrice
public import SFM.BaseFieldTree

/-!
# The exact measured price loss of the stable sort

Subtracting a common offset makes all coefficients dyadic. At most
one nonempty run per occupied position is needed for the old order,
and one per occupied position and key for the new order.
-/

@[expose] public section
namespace SFM.BaseField.Scene
open Finset Interleave Runs Slots
noncomputable section

variable {α ι B Z : Type} [DecidableEq α] [Fintype B] [DecidableEq B] [Fintype Z]
    {R : Scene α ι B Z} {P : Finset α} {l : List ι} {f : Finset α → ℝ}

def loss (R : Scene α ι B Z) (f : Finset α → ℝ) (P : Finset α) (l : List ι) :=
  R.score f P l - R.score f P (R.sorted l)

theorem Segment.loss_nn (h : R.Segment P l) (hf : IsSubmodular f) (ho : R.Ordered l) :
    0 ≤ R.loss f P l :=
  sub_nonneg.mpr ((h.perm (R.sorted_perm l)).support_le hf (R.sorted_perm l).symm ho)

theorem Segment.loss_le (h : R.Segment P l) (hf : IsSubmodular f)
    (hd : R.Drop f P l (R.sorted l)) : R.loss f P l ≤ 2 * R.residual f P l := by
  have hh := (h.perm (R.sorted_perm l)).residual_nn hf
  rw [loss]
  exact (le_abs_self _).trans ((abs_sub_comm _ _).le.trans
    (hd.trans (mul_le_mul_of_nonneg_left (sub_le_self _ hh) zero_le_two)))

theorem offset_score (R : Scene α ι B Z) (f : Finset α → ℝ) (P : Finset α)
    (l : List ι) (o : ℝ) :
    scan R.atom (price R.atom f (fun i => R.q (R.label i) - o)) P l =
      R.score f P l - o * (f (P ∪ cover R.atom l) - f P) := by
  unfold score priceScan
  induction l generalizing P with
  | nil => simp [scan,cover]
  | cons i l ih =>
    rw [scan,scan,ih,price,price,Function.comp_apply,cover,← union_assoc]
    ring

theorem invoice (P : Finset α) (ho : R.Ordered l) {o : ℝ} {d N : ℕ}
    (hv : Small d N (fun i => R.q (R.label i) - o) l) :
    ∃ I : Invoice α (R.positions l * (R.keys.length+1)) d N, ∀ f, I.value f = R.loss f P l := by
  let v (i : ι) := R.q (R.label i) - o
  have h : l.Pairwise (fun i j => v j ≤ v i) :=
    List.Pairwise.imp (fun h => sub_le_sub h le_rfl) ho
  have hc : (occupied v l).card ≤ R.positions l := by
    have hh : occupied v l ⊆ (occupied (R.q ∘ R.label) l).image (fun z => z-o) := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := (mem_occupied _).mp hx
      exact mem_image.mpr ⟨_, (mem_occupied _).mpr ⟨i,hi,rfl⟩, rfl⟩
    exact (card_le_card hh).trans card_image_le
  obtain ⟨I,hi⟩ := (Priced.sorted (P := P) (A := R.atom) h hv).pad hc
  obtain ⟨J,hj⟩ := (Priced.groups (P := P) (A := R.atom) R.key R.keys h hv).pad
    (Nat.mul_le_mul_right _ hc)
  rw [Nat.mul_succ,Nat.add_comm]
  refine ⟨I.join J.flip,fun f => ?_⟩
  rw [Invoice.join_value,Invoice.flip_value,hi,hj]
  change scan R.atom (price R.atom f v) P l +
    -scan R.atom (price R.atom f v) P (R.sorted l) = _
  unfold v
  rw [offset_score,offset_score,← PriceTransport.Path.cover_perm R.atom (R.sorted_perm l),loss]
  ring

end
end SFM.BaseField.Scene
