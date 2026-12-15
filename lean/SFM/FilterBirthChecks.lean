module

public import SFM.FilterBirth
public import SFM.InformationCostHistory

/-!
# Ordinary birth checks from the public history alone

Each fixed-bit list is the set of labels that have ever approached the
bit. The first approach is a stopping time. The permanent graph uses
the current posterior before the decision whether to continue.
-/

@[expose] public section
namespace SFM.FilterBirth
open Finset Movement Resample Information Ticks Budget InformationCost
open scoped Classical
noncomputable section

variable {Ω T L : Type*} [Fintype Ω] (H : History Ω T)
  (X : L → Ω → Bool) (d : ℝ) (z i : L) (N : ℕ)

/-- The last time is also tested, even when there was no earlier approach. -/
def approach (x : Ω) (t : ℕ) := eligible H X d t x i z ∨ t = N

theorem possible (x : Ω) : ∃ t, approach H X d z i N x t := ⟨N, .inr rfl⟩

def firstTime (x : Ω) := Nat.find (possible H X d z i N x)

theorem first_iff (x : Ω) (t : ℕ) :
    firstTime H X d z i N x ≤ t ↔ ∃ j, j ≤ t ∧ approach H X d z i N x j := by
  constructor
  · intro h
    exact ⟨_, h, Nat.find_spec (possible H X d z i N x)⟩
  · rintro ⟨j,hj,h⟩
    exact (Nat.find_min' _ h).trans hj

theorem first_public {t : ℕ} {a b : Ω} (he : H.info t a = H.info t b) :
    firstTime H X d z i N a ≤ t ↔ firstTime H X d z i N b ≤ t := by
  rw [first_iff, first_iff]
  refine exists_congr fun j => and_congr_right fun hj => ?_
  rw [approach, approach, eligible_public H X d (H.earlier hj he)]

def firstStop : Stop H where
  time := firstTime H X d z i N
  known := by
    intro t a b he ht
    have hb := (first_public H X d z i N he).mp ht
    apply le_antisymm
    · exact (first_public H X d z i N (H.earlier hb he)).mpr le_rfl
    · exact (first_public H X d z i N (H.earlier ht he)).mp le_rfl

def approached (a : Ω) := ∃ t, t ≤ N ∧ eligible H X d t a i z

theorem approached_iff (x : Ω) :
    approached H X d z i N x ↔ eligible H X d (firstTime H X d z i N x) x i z := by
  constructor
  · rintro ⟨t,ht,h⟩
    have hj := (first_iff H X d z i N x t).mpr ⟨t, le_rfl, .inl h⟩
    rcases Nat.find_spec (possible H X d z i N x) with he | he
    · exact he
    · change firstTime H X d z i N x = N at he
      rwa [le_antisymm hj (he.symm ▸ ht)]
  · intro h
    exact ⟨_, (first_iff H X d z i N x N).mpr ⟨N, le_rfl, .inr rfl⟩, h⟩

theorem first_bound (hd : 0 ≤ d) :
    prob H.μ.p (fun x => approached H X d z i N x ∧ X i x ≠ X z x) ≤ d := by
  let u := firstStop H X d z i N
  rw [← avg_prob H.μ u.view]
  conv_rhs => rw [← avg_const H.μ d]
  apply avg_mono
  intro a _
  by_cases h : approached H X d z i N a
  · apply le_trans (prob_mono (kernel_nonneg H.μ u.view a)
      (fun x (hx : approached H X d z i N x ∧ X i x ≠ X z x) => hx.2))
    rw [Stop.row]
    exact (approached_iff H X d z i N a).mp h
  · apply le_trans (le_of_eq ?_) hd
    apply sum_eq_zero
    intro x _
    by_cases he : u.view x = u.view a
    · have ht : firstTime H X d z i N x = firstTime H X d z i N a := congrArg Prod.fst he
      have h' : ¬approached H X d z i N x := by
        intro hh
        apply h
        rw [approached_iff] at hh ⊢
        have he' : H.info (firstTime H X d z i N a) x = H.info (firstTime H X d z i N a) a := u.view_sound he
        rwa [ht, eligible_public H X d he'] at hh
      simp [flag, h']
    · simp [kernel, he]

variable [Fintype L]

def star (x : Ω) : ℝ :=
  ∑ j, flag (fun a => approached H X d z j N a ∧ X j a ≠ X z a) x

theorem star_mean (hd : 0 ≤ d) :
    avg H.μ (star H X d z N) ≤ Fintype.card L * d := by
  unfold star
  rw [avg_sum]
  simpa only [sum_const, card_univ, nsmul_eq_mul, avg, prob] using
    (sum_le_sum (s := univ) (fun j _ => first_bound H X d z j N hd))

theorem star_mono (x : Ω) : Monotone (fun t => star H X d z t x) := by
  intro i j hij
  apply sum_le_sum
  intro k _
  unfold flag
  split
  · next h =>
    obtain ⟨⟨t, ht, he⟩, hx⟩ := h
    rw [ite_eq_left (And.intro (show approached H X d z k j x
      from ⟨t, ht.trans hij, he⟩) hx)]
  · split <;> simp

theorem star_markov {B : ℝ} (hd : 0 < d) :
    B * prob H.μ.p (fun a => B * d < star H X d z N a) ≤ Fintype.card L := by
  apply le_of_mul_le_mul_right _ hd
  apply le_trans _ (star_mean H X d z N hd.le)
  rw [mul_right_comm]
  change B * d * avg H.μ _ ≤ _
  rw [← avg_scale]
  apply avg_mono
  intro x _
  rw [flag]
  split
  · next h => simpa using h.le
  · rw [mul_zero]
    exact sum_nonneg fun _ _ => by unfold flag; split <;> simp

end
end SFM.FilterBirth
