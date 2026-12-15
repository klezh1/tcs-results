module

public import SFM.InformationCost

/-!
# Slots for a complete graph update

At each ordinary time we repeat the current transcript while registering
the new graph. Reserve one further slot for a flag change and only then
permit the next observation. This stretching has no effect on either
endpoint law of a stopped experiment. It preserves disjointness, even
for empty intervals and intervals with shared endpoints.
-/

@[expose] public section
namespace SFM.InformationCost
open Finset Budget Resample Movement Ticks Information
open scoped Classical
noncomputable section

variable (L : Type*) [Fintype L] {Ω T ι ε Y : Type*} [Fintype Ω]
    {H : History Ω T} {n C R : ℕ}

def capacity := 4 * Fintype.card L * Nat.log 2 (Fintype.card L)
def slots := capacity L + 2

def flagSlot (t : ℕ) := slots L * t + capacity L
def stamp (t : ℕ) := slots L * t + (capacity L + 1)
def horizon (R : ℕ) := slots L * (R + 1)

theorem slots_pos : 0 < slots L := by unfold slots; omega

theorem flag_slot (t : ℕ) : flagSlot L t + 1 = stamp L t := by
  unfold flagSlot stamp
  omega

theorem stamp_succ (t : ℕ) : stamp L t + 1 = slots L * (t + 1) := by
  rw [stamp, Nat.mul_succ]
  unfold slots
  omega

theorem stamp_strict : StrictMono (stamp L) := by
  intro i j hij
  exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hij (slots_pos L)) _

theorem stamp_div (t : ℕ) : stamp L t / slots L = t := by
  rw [stamp, Nat.mul_add_div (slots_pos L), Nat.div_eq_of_lt
    (show capacity L + 1 < slots L by unfold slots; omega), Nat.add_zero]

theorem stamp_le {t : ℕ} (h : t ≤ R) : stamp L t ≤ horizon L R := by
  refine ((stamp_strict L).monotone h).trans ?_
  rw [horizon, ← stamp_succ]
  exact Nat.le_succ _

theorem horizon_le (hn : 2 ≤ n) (hL : Fintype.card L ≤ 2*n) (ht : R ≤ n^C) :
    horizon L R ≤ n^(C+8) := by
  have hn' : 0 < n := by omega
  have hlog := (Nat.log_le_self 2 (Fintype.card L)).trans hL
  have hc : capacity L ≤ 16 * n^2 :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hL) hlog).trans_eq (by ring)
  have hslots : slots L ≤ 18 * n^2 := by
    unfold slots
    have : 0 < n^2 := by positivity
    omega
  have hR : R + 1 ≤ 2*n^C := by
    have : 0 < n^C := by positivity
    omega
  have hg : 36 ≤ n^6 := le_trans (by decide) (Nat.pow_le_pow_left hn 6)
  refine (Nat.mul_le_mul hslots hR).trans ?_
  calc
    _ = 36 * (n^C * n^2) := by ring
    _ ≤ n^6 * (n^C * n^2) := Nat.mul_le_mul_right _ hg
    _ = n^(C+8) := by rw [pow_add]; ring

def stretch (H : History Ω T) : History Ω T where
  μ := H.μ
  info t := H.info (t / slots L)
  refines _ _ _ he := H.earlier (Nat.div_le_div_right (Nat.le_succ _)) he

def lift (u : Stop H) : Stop (stretch L H) where
  time a := stamp L (u.time a)
  known := by
    intro t a b he h
    have ht := Nat.div_le_div_right (c := slots L) h
    rw [stamp_div] at ht
    exact congrArg (stamp L) (u.known _ _ _ he ht)

theorem lift_view (u : Stop H) (a b : Ω) :
    (lift L u).view a = (lift L u).view b ↔ u.view a = u.view b := by
  simp only [Stop.view, lift, stretch, stamp_div, Prod.mk.injEq,
    (stamp_strict L).injective.eq_iff]

theorem lift_row (u : Stop H) (a : Ω) :
    kernel (stretch L H).μ (lift L u).view a = kernel H.μ u.view a := by
  rw [Stop.row, Stop.row]
  simp only [lift, stretch, stamp_div]

theorem lift_trial (u v : Stop H) (a : Ω) (trial : Ω → Y) (he : SameAt u v a trial) :
    SameAt (lift L u) (lift L v) a trial := by
  intro x y hx hy hxa hya
  rw [lift_view]
  exact he x y hx hy ((lift_view L _ _ _).mp hxa) ((lift_view L _ _ _).mp hya)

theorem lift_intervals (u v : ι → Stop H) (hv : Intervals R u v) :
    Intervals (horizon L R) (fun i => lift L (u i)) (fun i => lift L (v i)) := by
  refine ⟨fun i a => (stamp_strict L).monotone (hv.order i a),
    fun i a => stamp_le L (hv.last i a), ?_⟩
  intro t a i j hi hj
  change stamp L ((u i).time a) ≤ t ∧ t < stamp L ((v i).time a) at hi
  change stamp L ((u j).time a) ≤ t ∧ t < stamp L ((v j).time a) at hj
  have hs {x y : ℕ} : stamp L x < stamp L y ↔ x < y := (stamp_strict L).lt_iff_lt
  have h₁ := hs.mp (hi.1.trans_lt hi.2)
  have h₂ := hs.mp (hj.1.trans_lt hj.2)
  have h₃ := hs.mp (hi.1.trans_lt hj.2)
  have h₄ := hs.mp (hj.1.trans_lt hi.2)
  exact hv.disjoint (max ((u i).time a) ((u j).time a)) a i j
    ⟨le_max_left _ _, max_lt h₁ h₄⟩ ⟨le_max_right _ _, max_lt h₃ h₂⟩

/-- There is one possible removal time for each epoch. The optional
time is a latent variable, not a public stopping time. -/
def liftErase (erase : ε → Ω → Option ℕ) (e : ε) (a : Ω) :=
  (erase e a).map (flagSlot L)

theorem lift_mass [Fintype ε] (H : History Ω T) (erase : ε → Ω → Option ℕ) :
    Journal.erasureMass (stretch L H) (liftErase L erase) = Journal.erasureMass H erase := by
  simp [Journal.erasureMass, liftErase, stretch]

end
end SFM.InformationCost
