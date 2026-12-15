module
public import SFM.EpochCountsMotion
public import SFM.FilterBand

/-!
# Stopped observations for the rejected-mass test

The slot fixes a time and two recorded endpoints, including loops when
the other endpoint is a fixed bit. Registration at this slot is public
at that time. The distance band uses the posterior at the same birth
as the matching ledger.
-/

@[expose] public section
namespace SFM.EpochCounts.Marking
open Finset Movement Resample Information Ticks Ticks.History Budget
open InformationCost (unit unit_pos)
open scoped Classical
noncomputable section

abbrev Ticket (N : ℕ) (L : Type*) := Fin (N+1) × L × L
abbrev Bands (n : ℕ) := Option Bool × InformationCost.Levels n

variable {Ω T L E : Type*} [Fintype Ω] {H : History Ω T} {N n : ℕ}
   {U : Schedule H L E N} (s : Scale) (X : L → Ω → Bool) (z : Bool → L)

def edge (pin : Option Bool) (i : Ticket N L) := (i.2.1,target z pin i.2.2)

def entry (b : ℕ) (i : Ticket N L) : MatchedPair L :=
  ⟨i.2.1,i.2.2,b,i.1.val⟩

theorem entry_inj (b : ℕ) : Function.Injective (entry (L := L) (N := N) b) := by
  intro i j h
  exact Prod.ext (Fin.ext (congrArg MatchedPair.chosen h))
    (Prod.ext (congrArg MatchedPair.left h) (congrArg MatchedPair.right h))

theorem dist (w : Ω → ℝ) (p : L × L) :
    (Readout.raw X w).d p.1 p.2 = prob w (FilterEpoch.split X p) := by
  simp only [Readout.raw,gap_eq,true_and]
  rfl

theorem difference (w : Ω → ℝ) (G : Ω → Prop) (p : L × L) :
    (Readout.raw X w).d p.1 p.2 - (reading X w G).joint p.1 p.2 =
      prob w (fun x => FilterEpoch.split X p x ∧ ¬G x) := by
  rw [sub_eq_iff_eq_add,dist,reading]
  dsimp only
  rw [gap_eq]
  unfold prob
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ => by
    by_cases h : G x <;> by_cases he : X p.1 x = X p.2 x <;> simp [flag,h,FilterEpoch.split,he]

theorem bands_small (hm : (matchingFactor n : ℝ) ≤ s.p 1) :
    (Fintype.card (Bands n) : ℝ) ≤ s.p 1000 := by
  have h : ((Nat.log 2 (n^3) + 3 : ℕ) : ℝ) ≤ s.p 1 := by
    refine le_trans ?_ hm
    exact Nat.cast_le.mpr (by have := levels_small n; omega)
  simp only [Bands,Fintype.card_prod,Fintype.card_option,Fintype.card_bool,Fintype.card_fin,
    Nat.cast_mul]
  exact (mul_le_mul (by norm_num : (((2+1:ℕ) : ℝ)) ≤ 32) h (Nat.cast_nonneg _) (by norm_num)).trans
    (s.step_le (by decide))

namespace Program
variable (P : Program U) (e : E) (pin : Option Bool) (l : InformationCost.Levels n)

def on (i : Ticket N L) (a : Ω) :=
  entry ((U.born e).time a) i ∈ P.selected s X z e (.missing pin) a ∧
    unit l / 2 ≤ prob (U.source e a) (FilterEpoch.split X (edge z pin i)) ∧
    prob (U.source e a) (FilterEpoch.split X (edge z pin i)) ≤ unit l

theorem seen {i : Ticket N L} {a b : Ω} (he : H.info i.1.val a = H.info i.1.val b)
    (h : P.on s X z e pin l i a) : P.on s X z e pin l i b := by
  have hp := (P.receipt s X z h.1).1
  have ht : (U.born e).time a ≤ i.1.val := (P.when_on _ _ _ hp).1
  have hb := (U.born e).known _ _ _ he ht
  have hv : (U.born e).view a = (U.born e).view b := by
    rw [Stop.view,Stop.view,H.earlier ht he,hb]
  rw [on,← hb,Schedule.source,← fiber_eq H.μ _ hv]
  exact ⟨(P.offers s X z e (.missing pin)).public_record N he _ le_rfl h.1,h.2⟩

def slot : Epoch.Selections Ω (Ticket N L) T where
  view i := H.info i.1.val
  active := P.on s X z e pin l
  publicChoice _ _ _ he := ⟨P.seen s X z e pin l he,P.seen s X z e pin l he.symm⟩

theorem threshold {i : Ticket N L} {a : Ω} (h : P.on s X z e pin l i a) :
    s.p (-960000) * (unit l / 2) ≤ prob (kernel H.μ (H.info i.1.val) a)
      (fun x => FilterEpoch.split X (edge z pin i) x ∧ ¬kept P.erase e i.1.val x) := by
  have hf := (P.receipt s X z h.1).2.2.2.2
  let p := edge z pin i
  refine lower_of_trigger s _ _ _ h.2.1 (prob_nonneg (kernel_nonneg _ _ _) _) (Or.inl ?_)
  rw [← difference X _ _ p,← dist X _ p]
  exact hf

theorem accounted (hn : 2 ≤ n) (hs : s.n = (n:ℝ)) {a : Ω} (ha : 0 < H.μ.p a)
    {p : MatchedPair L} (hp : p ∈ P.selected s X z e (.missing pin) a) :
    ∃ l : InformationCost.Levels n, ∃ i : Ticket N L,
      P.on s X z e pin l i a ∧ entry ((U.born e).time a) i = p := by
  obtain ⟨ht,hb,_,hd,_⟩ := P.receipt s X z hp
  have hh := (P.when_on _ _ _ ht).2.trans (U.intervals.last _ _)
  let i : Ticket N L := (⟨p.chosen,Nat.lt_succ_of_le hh⟩,p.left,p.right)
  have he : entry ((U.born e).time a) i = p := by rw [← hb]; rfl
  have h₁ : 1 / (n:ℝ)^3 ≤ prob (U.source e a) (FilterEpoch.split X (edge z pin i)) := by
    rw [← dist]
    exact (Schedule.lower s hs).trans hd
  have h₂ := prob_le_one (kernel_nonneg H.μ (U.born e).view a)
    (kernel_total _ _ ha) (FilterEpoch.split X (edge z pin i))
  obtain ⟨l,h₃,h₄⟩ := InformationCost.round_up hn h₁ (h₂.trans (by norm_num))
  exact ⟨l,i,⟨he.symm ▸ hp,by linarith only [h₄],h₃⟩,he⟩

end Program
end
end SFM.EpochCounts.Marking
