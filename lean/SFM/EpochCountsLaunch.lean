module
public import SFM.EpochCountsRun

/-!
# Updating the support lists at a launch

Only public birth statistics, the current ordinary row and the archived
matching are used. In particular neither the end of this epoch nor the
future hitting time of any endpoint is an input. The same archive
recovers earlier supports for the binary counters.
-/

@[expose] public section
namespace SFM.EpochCounts
open Finset Movement Resample Information Ticks Ticks.History Budget CenterUpdate
open scoped Classical
noncomputable section

variable {Ω T L E R : Type*} [Fintype Ω] {H : History Ω T} {N n : ℕ}

structure Readout (L : Type*) where
  p : L → ℝ
  d : L → L → ℝ

namespace Readout

def raw (X : L → Ω → Bool) (w : Ω → ℝ) : Readout L :=
  ⟨means X w,fun i j => gap (fun _ => True) (X i) (X j) w⟩

def weights (X : L → Ω → Bool) (w : Ω → ℝ) : Readout L :=
  raw X fun x => w x / ∑ y, w y

def coeff (x : Readout L) (s : Scale) (U : Finset L) (i : L) :=
  Density.coeff s {z | ∃ W : Finset L, W ⊆ U ∧ s.p 31680000 ≤ W.card ∧
      ∀ k ∈ W, |z - x.p k| ≤ s.p (-960000)/20} (x.p i)

end Readout

structure Launch (L : Type*) where
  time : ℕ
  active : Finset L
  first : Readout L

namespace Launch

def fails (B : Launch L) (s : Scale) (r : ℝ) (y : Readout L) (z : L × L) :=
  let x := B.first
  let q := x.coeff s B.active
  let d := x.d z.1 z.2
  s.p (-32000032) ≤ d ∧ s.p (-4) *
    (birthMetric s (q z.1) (q z.2) d (x.p z.1 - x.p z.2) + r * d) <
    |(y.p z.1 - y.p z.2) - (x.p z.1 - x.p z.2)|

def batch (B : Launch L) (s : Scale) (r : ℝ) (t : ℕ) (y : Readout L) :=
  ((B.active ×ˢ B.active).filter (B.fails s r y)).image
    fun z => (⟨z.1,z.2,B.time,t⟩ : MatchedPair L)

end Launch

abbrev Ledger (L R : Type*) := R → Finset (MatchedPair L)

namespace Ledger

def empty : Ledger L R := fun _ => ∅

def after (P : Ledger L R) (s : Scale) (r : R → ℝ) (t : ℕ)
    (B : Option (Launch L)) (y : Readout L) : Ledger L R :=
  match B with
  | none => P
  | some b => fun k => Selection.extend (P k) (b.batch s (r k) t y)

def support [Fintype L] [Fintype R] (P : Ledger L R) (r : R → ℝ)
    (j : R) (birth u : ℕ) : Finset L :=
  univ.filter fun i => ∃ k, r j ≤ r k ∧ ∃ p ∈ P k,
    p.birth = birth ∧ p.chosen ≤ u ∧ p.endpoint i

theorem growing [Fintype L] [Fintype R] (P : Ledger L R) (r : R → ℝ)
    (j : R) (birth : ℕ) : Monotone (P.support r j birth) := by
  intro u v huv i hi
  obtain ⟨k,hk,p,hp,hb,ht,h⟩ := (mem_filter.mp hi).2
  exact mem_filter.mpr ⟨mem_univ _, k, hk, p, hp, hb, ht.trans huv, h⟩

theorem mem_support [Fintype L] [Fintype R] (P : Ledger L R) (r : R → ℝ)
    (j : R) (birth u : ℕ) (i : L) :
    i ∈ P.support r j birth u ↔ ∃ k, r j ≤ r k ∧ ∃ p ∈ P k,
      p.birth = birth ∧ p.chosen ≤ u ∧ p.endpoint i :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩

end Ledger

namespace Schedule

variable (U : Schedule H L E N) (X : L → Ω → Bool)

def notice (a : Ω) (e : E) : Launch L :=
  ⟨(U.born e).time a,U.active e a,Readout.raw X (U.source e a)⟩

def launch (t : ℕ) (a : Ω) : Option (Launch L) :=
  if h : ∃ e, U.available t a e then some (U.notice X a h.choose) else none

theorem unique {t : ℕ} {a : Ω} {e f : E} (he : U.available t a e) (hf : U.available t a f) :
    e = f := by
  have h₁ := he.1
  have h₂ := he.2.1
  have h₃ := hf.1
  have h₄ := hf.2.1
  exact U.intervals.disjoint (t-1) a e f ⟨by omega,by omega⟩ ⟨by omega,by omega⟩

theorem present {t : ℕ} {a : Ω} {e : E} (h : U.available t a e) :
    U.launch X t a = some (U.notice X a e) := by
  unfold launch
  split
  · next hh => rw [U.unique hh.choose_spec h]
  · next hh => exact (hh ⟨_,h⟩).elim

theorem launch_known {t : ℕ} {a b : Ω} (he : H.info t a = H.info t b) :
    U.launch X t a = U.launch X t b := by
  by_cases h : ∃ e, U.available t a e
  · obtain ⟨e,h⟩ := h
    obtain ⟨hb,hv⟩ := U.current_birth he h
    rw [U.present X h,U.present X hb,notice,notice,U.public_labels _ _ _ hv,
      show (U.born e).time a = (U.born e).time b from congrArg Prod.fst hv,
      source,source,fiber_eq H.μ _ hv]
  · have h' : ¬ ∃ e, U.available t b e := by
      rintro ⟨e,hh⟩
      exact h ⟨e,(U.current_birth he.symm hh).1⟩
    rw [launch,launch,dite_eq_right h,dite_eq_right h']

variable [Fintype E] (s : Scale)

def archive (r : R → ℝ) (t : ℕ) (a : Ω) : Ledger L R :=
  fun j => (U.offers s X (r j)).state a t

theorem initial (r : R → ℝ) (a : Ω) : U.archive X s r 0 a = Ledger.empty := rfl

theorem step (r : R → ℝ) (t : ℕ) (a : Ω) :
    (U.archive X s r t a).after s r t (U.launch X t a)
      (Readout.raw X (kernel H.μ (H.info t) a)) = U.archive X s r (t+1) a := by
  by_cases h : ∃ e, U.available t a e
  · obtain ⟨e,h⟩ := h
    have he : (univ.filter (U.available t a)) = {e} := by
      ext f
      simp only [mem_filter,mem_univ,true_and,mem_singleton]
      exact ⟨fun hf => U.unique hf h, fun he => he.symm ▸ h⟩
    rw [U.present X h]
    funext j
    simp only [Ledger.after,archive]
    rw [Selection.Offers.state]
    have hh : (U.offers s X (r j)).batch t a = U.batchAt s X (r j) t a e := by
      rw [offers]
      dsimp only
      rw [he,singleton_biUnion]
    rw [hh]
    rfl
  · rw [launch,dite_eq_right h, Ledger.after]
    funext j
    let B := U.offers s X (r j)
    have he : B.batch t a = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨e,he,_⟩ := (U.in_batch s X).mp hp
      exact h ⟨e,he⟩
    apply Subset.antisymm (B.grows a (Nat.le_succ t))
    apply le_trans (Selection.possible (B.state a t) (B.batch t a)).choose_spec.2.1
    rw [he,union_empty]

variable [Fintype L] {s}

theorem archive_support (D : Grid s n) (hn : s.n = (n:ℝ)) (a : Ω)
    (t : ℕ) (ht : t ≤ N) (j : D.Radius) (birth u : ℕ) (hu : u ≤ t) :
    (U.archive X s D.radius (t+1) a).support D.radius j birth u =
      Levels.growing (U.run X D hn) j a birth u := by
  ext i
  rw [Ledger.mem_support,Levels.growing_mem]
  constructor
  · rintro ⟨k,hk,p,hp,hb,hh,hi⟩
    exact ⟨k,hk,p,(U.offers s X (D.radius k)).grows a (Nat.succ_le_succ ht) hp,hb,hh,hi⟩
  · rintro ⟨k,hk,p,hp,hb,hh,hi⟩
    let O := U.offers s X (D.radius k)
    exact ⟨k,hk,p,O.grows a (Nat.succ_le_succ (hh.trans hu))
      (O.offered (t := N+1) hp).2.2,hb,hh,hi⟩

end Schedule
end
end SFM.EpochCounts
