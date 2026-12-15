module

public import SFM.EpochCountsTickets

/-!
# Pathwise crossing budget for rejected-pair receipts

A start with no erased path admits no positive activation. Every other
start uses the birth calibration already needed for the filter. The
full realized list is a matching in the real case. In the fixed case
each real label is used at most once, so the registered star suffices.
-/

@[expose] public section
namespace SFM.EpochCounts.Marking.Program
open Finset Movement Resample Information Ticks Ticks.History Budget
open InformationCost (unit unit_pos)
open scoped Classical
noncomputable section

variable {Ω T L E : Type*} [Fintype Ω] {H : History Ω T} {N n : ℕ}
   {U : Schedule H L E N} (P : Program U) (s : Scale) (X : L → Ω → Bool) (z : Bool → L)

theorem carried {e : E} {t : ℕ} {a x : Ω} (ha : 0 < H.μ.p a) (h : P.awake e t a)
    (hx : 0 < kernel H.μ (H.info t) a x) : 0 < U.source e a x := by
  have he : H.info t a = H.info t x := by
    by_contra he
    simp [kernel,Ne.symm he] at hx
  have ht := (P.when_on _ _ _ h).1
  have hv : (U.born e).view a = (U.born e).view x := by
    rw [Stop.view,Stop.view,H.earlier ht he,(U.born e).known _ _ _ he ht]
  have hp : 0 < H.μ.p x := lt_of_le_of_ne (H.μ.nonneg x) fun hx' => hx.ne' (by
    simp [kernel,← hx'])
  rw [Schedule.source,kernel,ite_eq_left hv.symm]
  exact div_pos hp (mass_pos _ _ ha)

theorem absent {e : E} {pin : Option Bool} {l : InformationCost.Levels n}
    {i : Ticket N L} {a : Ω} (ha : 0 < H.μ.p a)
    (h : ∀ x, 0 < U.source e a x → P.erase e x = none) :
    ¬ P.on s X z e pin l i a := by
  intro hi
  have h₀ := (mul_pos (s.positive _) (half_pos (unit_pos _))).trans_le
    (P.threshold s X z e pin l hi)
  apply h₀.ne'
  apply sum_eq_zero
  intro x _
  rcases (kernel_nonneg H.μ (H.info i.1.val) a x).eq_or_lt with hx|hx
  · rw [← hx,zero_mul]
  have he := h x (P.carried ha (P.receipt s X z hi.1).1 hx)
  have hh : kept P.erase e i.1.val x := by simp [kept,he]
  simp [flag,hh]

theorem separate {e : E} {pin : Option Bool} {l : InformationCost.Levels n}
    {i j : Ticket N L} {a : Ω} (hi : P.on s X z e pin l i a)
    (hj : P.on s X z e pin l j a) {x : L} (hp : x ∈ FilterEpoch.ends i.2)
    (hq : x ∈ FilterEpoch.ends j.2) : i = j := by
  have hp' : x = i.2.1 ∨ x = i.2.2 := by simpa only [FilterEpoch.ends,mem_insert,
    mem_singleton] using hp
  have hq' : x = j.2.1 ∨ x = j.2.2 := by simpa only [FilterEpoch.ends,mem_insert,
    mem_singleton] using hq
  exact entry_inj _ (P.chosen_eq s X z hi.1 hj.1 (i := x) hp' hq')

variable [Fintype L] (n : ℕ)

def Calibrated := ∀ e a, ∀ ha : 0 < H.μ.p a,
  (∀ x, 0 < U.source e a x → P.erase e x = none) ∨
    FilterBirth.Valid X z s n (startLaw (U.born e) ha)

section
variable {n} (hc : P.Calibrated s X z n) (e : E) (pin : Option Bool)
  (l : InformationCost.Levels n) {a : Ω} (ha : 0 < H.μ.p a)

include hc ha in
theorem crossings (I : Finset (Ticket N L))
    (hi : ∀ i ∈ I, P.on s X z e pin l i a) :
    ∑ i ∈ I, flag (FilterEpoch.split X (edge z pin i)) a ≤
      FilterBirth.bound s * unit l := by
  rcases hc e a ha with h|V
  · have he : I = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun i h' => P.absent s X z ha h (hi i h'))
    rw [he,sum_empty]
    exact mul_nonneg (s.nn _) (unit_pos l).le
  have hx : 0 < (startLaw (U.born e) ha).p a := by
    rw [startLaw]
    dsimp only
    rw [kernel,ite_eq_left rfl]
    exact div_pos ha (mass_pos _ _ ha)
  cases pin with
  | none =>
    have hd (i) (h : i ∈ I) : (edge z none i).1 ≠ (edge z none i).2 :=
      (P.receipt s X z (hi i h).1).2.2.1.2.2
    obtain ⟨M,hm,hp,hx'⟩ := FilterEpoch.make_matching X a (edge z none) I hd
      (fun i h j h' hn => disjoint_left.mpr fun _ h₁ h₂ =>
        hn (P.separate s X z (hi i h) (hi j h') h₁ h₂)) univ (fun _ _ => subset_univ _)
    have hu : Crossing.Uses (FilterBirth.close X (startLaw (U.born e) ha).p (unit l)) M := by
      intro i j he
      obtain ⟨k,hk,hke⟩ := hp (i,j) he
      have h := (hi k hk).2.2
      rw [hke] at h
      exact h
    exact hx'.symm.trans_le (V.matching l a hx M hm hu)
  | some b =>
    let f := fun (i : Ticket N L) => i.2.1
    let g := fun i => flag (fun x =>
      FilterBirth.close X (startLaw (U.born e) ha).p (unit l) i (z b) ∧ X i x ≠ X (z b) x) a
    have he : ∑ i ∈ I, flag (FilterEpoch.split X (edge z (some b) i)) a =
        ∑ j ∈ I.image f, g j := by
      rw [sum_image]
      · apply sum_congr rfl
        intro i h
        have hh : FilterBirth.close X (startLaw (U.born e) ha).p (unit l) (f i) (z b) :=
          (hi i h).2.2
        simp only [g,flag,hh,true_and,FilterEpoch.split,edge,target,Option.elim]
        split_ifs
        · exact ite_eq_left (by assumption)
        · exact ite_eq_right (by assumption)
      · intro i h j h' hf
        apply P.separate s X z (hi i h) (hi j h') (x := f i)
        · exact mem_insert_self _ _
        · rw [hf]
          exact mem_insert_self _ _
    rw [he]
    refine le_trans ?_ (V.fixed l a hx b)
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by unfold g flag; split <;> simp)

include hc ha in
theorem hard :
    ∑ i, flag ((P.slot s X z e pin l).hit
      (fun i => FilterEpoch.split X (edge z pin i)) i) a ≤ s.p 32001000 * unit l := by
  let I := univ.filter fun i => P.on s X z e pin l i a
  refine le_trans ?_ ((P.crossings s X z hc e pin l ha I (fun i hi => (mem_filter.mp hi).2)).trans
    (mul_le_mul_of_nonneg_right (s.mono (by decide)) (unit_pos _).le))
  unfold I
  rw [sum_filter]
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  by_cases h : P.on s X z e pin l i a <;> simp [flag,Epoch.Selections.hit,slot,h]

def band : RemovedBand H.μ (Ticket N L) T s (fun a => P.erase e a ≠ none) where
  choices := P.slot s X z e pin l
  split i := FilterEpoch.split X (edge z pin i)
  keep i := kept P.erase e i.1.val
  scale := unit l
  pos := unit_pos l
  hard _ h := P.hard s X z hc e pin l h
  nested _ _ _ := erased
  lower _ _ _ h := P.threshold s X z e pin l h

end
end
end SFM.EpochCounts.Marking.Program
