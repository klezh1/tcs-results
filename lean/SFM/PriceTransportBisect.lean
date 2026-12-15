module

public import SFM.PriceTransportMeasure

/-!
# Bisection with measured prefix sums

To sample a label with weight equal to its nonnegative mass, only
the total and one prefix total per level are needed. Each prefix
may be read by any fixed list of additional addresses. The policy
supports arbitrary measured continuations and an explicit fallback
at total weight zero.
-/

@[expose] public section
namespace SFM.PriceTransport.Bisect
open Finset MeasuredSample SampleGrid.Program
open scoped Classical
noncomputable section

variable {ι β : Type*} [LinearOrder β] (r : ι ↪ β)

def Prefix (A : Finset ι) := ∀ i ∈ A, ∀ j, r j < r i → j ∈ A

variable [DecidableEq ι] {A T : Finset ι}
    (ha : Prefix r A) (ht : Prefix r T) (hat : A ⊆ T)

include ha ht hat in
theorem split (n : ℕ) (hn : n ≤ (T \ A).card) :
    ∃ B, Prefix r B ∧ A ⊆ B ∧ B ⊆ T ∧ (B \ A).card = n := by
  induction n with
  | zero => exact ⟨A, ha, Subset.refl _,hat,by simp⟩
  | succ n ih =>
    obtain ⟨B,hb,hab,hbt,he⟩ := ih (Nat.le_of_succ_le hn)
    rw [card_sdiff_of_subset hat] at hn
    rw [card_sdiff_of_subset hab] at he
    have hp : (T \ B).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset hbt]
      omega
    obtain ⟨i,hi,hm⟩ := exists_min_image (T \ B) r hp
    obtain ⟨hit,hib⟩ := mem_sdiff.mp hi
    refine ⟨insert i B, ?_, hab.trans (subset_insert _ _), insert_subset hit hbt, ?_⟩
    · intro j hj k hk
      apply mem_insert_of_mem
      rcases mem_insert.mp hj with rfl | hj
      · by_contra he
        exact hk.not_ge (hm k (mem_sdiff.mpr ⟨ht j hit k hk, he⟩))
      · exact hb _ hj k hk
    · rw [card_sdiff_of_subset (hab.trans (subset_insert _ _)), card_insert_of_notMem hib]
      have := card_le_card hab
      omega

include ha ht hat in
theorem half (d : ℕ) (hn : (T \ A).card ≤ 2^(d+1)) :
    ∃ B, Prefix r B ∧ A ⊆ B ∧ B ⊆ T ∧ (B \ A).card ≤ 2^d ∧ (T \ B).card ≤ 2^d := by
  obtain ⟨B,hb,hab,hbt,he⟩ :=
    split r ha ht hat (min ((T \ A).card) (2^d)) (min_le_left _ _)
  refine ⟨B,hb,hab,hbt,he.trans_le (min_le_right _ _),?_⟩
  rw [card_sdiff_of_subset hat, pow_succ] at hn
  rw [card_sdiff_of_subset hab, card_sdiff_of_subset hat] at he
  rw [card_sdiff_of_subset hbt]
  have := card_le_card hab
  omega

theorem split_sets {B : Finset ι} (hab : A ⊆ B) (hbt : B ⊆ T) :
    Disjoint (B \ A) (T \ B) ∧ B \ A ∪ T \ B = T \ A := by
  constructor
  · exact disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 (mem_sdiff.mp hi).1
  · ext i
    simp only [mem_union,mem_sdiff]
    have ha : i ∈ A → i ∈ B := fun hi => hab hi
    have hb : i ∈ B → i ∈ T := fun hi => hbt hi
    tauto

variable {α Y : Type} {ι β : Type} [DecidableEq ι] [LinearOrder β]
  {S U V : Finset ι} {w : ι → Table α → ℝ} {v : ι → Goal α Y} {z : Goal α Y}

theorem select_split (hd : Disjoint U V) (he : U ∪ V = S)
    (f : Table α) (g : Y → ℝ) (hn : ∀ i, 0 ≤ w i f) :
    fraction (∑ i ∈ U, w i f) (∑ i ∈ S, w i f) * Choice.select U w v z f g +
      (1 - fraction (∑ i ∈ U, w i f) (∑ i ∈ S, w i f)) * Choice.select V w v z f g =
      Choice.select S w v z f g := by
  have hl := sum_nonneg (s := U) (fun i _ => hn i)
  have hr := sum_nonneg (s := V) (fun i _ => hn i)
  have hs : (∑ i ∈ S, w i f) = (∑ i ∈ U, w i f) + ∑ i ∈ V, w i f := by
    rw [← he,sum_union hd]
  by_cases hz : (∑ i ∈ S, w i f) = 0
  · have hL : ∑ i ∈ U, w i f = 0 := by linarith
    have hR : ∑ i ∈ V, w i f = 0 := by linarith
    simp [Choice.select, hz,hL,hR,fraction]
  have hp : (∑ i ∈ S, w i f) * fraction (∑ i ∈ U, w i f) (∑ i ∈ S, w i f) =
      ∑ i ∈ U, w i f := mass_mul_fraction hl (hs.ge.trans' (le_add_of_nonneg_right hr))
  have hq : (∑ i ∈ S, w i f) * (1-fraction (∑ i ∈ U, w i f) (∑ i ∈ S, w i f)) =
      ∑ i ∈ V, w i f := by rw [mul_sub,mul_one,hp,hs,add_sub_cancel_left]
  apply mul_left_cancel₀ hz
  rw [mul_add, ← mul_assoc, hp, ← mul_assoc, hq, Choice.scaled f g (fun i _ => hn i),
    Choice.scaled f g (fun i _ => hn i), Choice.scaled f g (fun i _ => hn i), ← he,sum_union hd]

variable [Fintype α] {h : History α}

theorem difference (hs : U ⊆ V)
    (hu : Measured h (fun f => ∑ i ∈ U, w i f))
    (hv : Measured h (fun f => ∑ i ∈ V, w i f)) :
    Measured h (fun f => ∑ i ∈ V \ U, w i f) := by
  have he (f : Table α) : (∑ i ∈ V \ U, w i f) = (∑ i ∈ V, w i f) - ∑ i ∈ U, w i f :=
    eq_sub_of_add_eq (sum_sdiff hs)
  simp_rw [he]
  exact hv.sub hu

variable [DecidableEq α] {q m : ℕ} {D : Decoder α Y}
    (r : ι ↪ β) (hn : ∀ f, IsSubmodular f → ∀ i, 0 ≤ w i f)
    (hv : ∀ i, Compiles h q D (v i)) (hz : Compiles h q D z)

def Reader (h : History α) (r : ι ↪ β) (w : ι → Table α → ℝ) (m : ℕ) :=
  ∀ S, Prefix r S → ∃ l : History α, l.length ≤ m ∧
    Measured (l ++ h) (fun f => ∑ i ∈ S, w i f)

omit [DecidableEq ι] [DecidableEq α] in
theorem Reader.mono (hr : Reader h r w m) {l : History α} (hl : h ⊆ l) :
    Reader l r w m := by
  intro S hs
  obtain ⟨u,hu,hm⟩ := hr S hs
  exact ⟨u, hu, hm.mono (fun {_} hi => List.mem_append.mpr ((List.mem_append.mp hi).imp_right (fun h => hl h)))⟩

include hn hv hz in
theorem compile (hr : Reader h r w m) (d : ℕ)
    (hu : Prefix r U) (hV : Prefix r V) (hs : U ⊆ V)
    (a : Measured h (fun f => ∑ i ∈ U, w i f))
    (b : Measured h (fun f => ∑ i ∈ V, w i f))
    (hc : (V \ U).card ≤ 2^d) :
    Compiles h (q + d*m) D (Choice.select (V \ U) w v z) := by
  induction d generalizing U V h with
  | zero =>
    simp only [pow_zero] at hc
    rw [zero_mul, Nat.add_zero]
    apply Choice.compile _ (fun f hf i _ => hn f hf i) (fun i _ => hv i) hz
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
    have hp := (Compiles.ratio hu' ht h₁ h₂).congr (w := Choice.select (V \ U) w v z)
      (fun f hf g => select_split hd heq f g (hn f hf))
    exact (read_list l hp).mono (by rw [Nat.succ_mul]; omega)

end
end SFM.PriceTransport.Bisect
