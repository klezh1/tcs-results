module
public import SFM.EpochCountsGrid

/-!
# The actual support list for the old metric

A high radius has one full support, and a low radius has one slot per
partition and binary-counter level. Unused slots are empty and have
zero depth. This supplies the comparison needed by the ordinary
extension lemma for the current epoch's own labels.
-/

@[expose] public section
namespace SFM.EpochCounts

open Finset Budget CenterUpdate
open scoped Classical
noncomputable section

variable {s : Scale} {n : ℕ} {α Ω : Type*} [Fintype α] [Fintype Ω]
  {D : Grid s n} {u : Visit α Ω}

abbrev Part (α : Type*) [Fintype α] (n : ℕ) := ScaleIndex n × Pass α × Pass α

abbrev Slot (D : Grid s n) (α : Type*) [Fintype α] := D.Radius × Option (Part α n)

abbrev Decks (D : Grid s n) (u : Visit α Ω) := ∀ k, Deck n (span u (D.radius k))

def decks (D : Grid s n) (u : Visit α Ω) : Decks D u :=
  fun k => (deck (span_pseudo (D.positive k.val).le)).some

namespace Stack
variable (S : Stack D α) (P : Decks D u) (t : ℕ)

def piece (k : D.Radius) : Option (Part α n) → Finset α
  | none => if s.p (-960000) < D.radius k then S.support k t else ∅
  | some (g,f,j) => if D.radius k ≤ s.p (-960000)
      then ((P k).counter (S.grows k) g f).bundle t j else ∅

theorem inside (k : D.Radius) (v : Option (Part α n)) :
    S.piece P t k v ⊆ S.support k t := by
  rcases v with _ | ⟨g,f,j⟩
  · rw [piece]
    split
    · exact Subset.rfl
    · exact empty_subset _
  · rw [piece]
    split
    · exact Counter.inside _ _ _
    · exact empty_subset _

def stored : Supports α (Slot D α) where
  r w := D.radius w.1
  lo w := (D.positive w.1.val).le
  hi w := D.high w.1
  exterior w := (S.piece P t w.1 w.2)ᶜ
  has w := (S.exterior w.1 t).mono (compl_subset_compl.mpr (S.inside P t w.1 w.2))

variable (A : Coefficients s u)

theorem ready (k : D.Radius) (hk : D.radius k ≤ s.p (-960000)) :
    (P k).Ready (S.grows k) (A.old (S.stored P t)) u.p t := by
  intro g f j _
  refine ⟨(k,some (g,f,j)),rfl,?_⟩
  intro v hv
  change v ∈ (S.piece P t k (some (g,f,j)))ᶜ at hv
  rw [piece,ite_eq_left hk] at hv
  exact mem_compl.mp hv

theorem full (k : D.Radius) (hk : s.p (-960000) < D.radius k) (i j : α) :
    fullTerm u (D.radius k) (S.exterior k t) i j ≤ (A.old (S.stored P t)).metric u.p i j := by
  let w : Slot D α := (k,none)
  have he : (A.old (S.stored P t)).outside w = (S.support k t)ᶜ := by
    change (S.piece P t k none)ᶜ = _
    rw [piece,ite_eq_left hk]
  apply le_trans _ ((A.old (S.stored P t)).piece_le u.p i j (some w))
  change shortcut (span u (D.radius k)) (fullDepth u (D.radius k) (S.exterior k t)) i j ≤
    shortcut (span u (D.radius k)) ((A.old (S.stored P t)).depth u.p w) i j
  apply min_le_min le_rfl
  have h₀ (v : α) : fullDepth u (D.radius k) (S.exterior k t) v ≤
      (A.old (S.stored P t)).depth u.p w v := by
    apply le_inf'
    intro y hy
    rw [he] at hy
    exact inf'_le _ hy
  exact add_le_add (h₀ i) (h₀ j)

theorem compare (hn : 2 ≤ n) (ha : s.n = (n:ℝ))
    (hd : ∀ i j, i ≠ j → s.p (-32000032) ≤ u.d i j) (k : D.Radius) (i j : α) :
    fullTerm u (D.radius k) (S.exterior k t) i j ≤
      32 * height α * (A.old (S.stored P t)).metric u.p i j := by
  rcases le_or_gt (D.radius k) (s.p (-960000)) with hk | hk
  · exact supports_bound (P k) (S.grows k) _ _ _ (S.ready P t A k hk) hn ha
      (D.low k) (D.high k) u.p_range u.d_pseudo hd u.d_le rfl (S.exterior k t) _ _
  · have h : 1 ≤ (height α : ℝ) := by exact_mod_cast height_pos α
    exact (S.full P t A k hk i j).trans (le_mul_of_one_le_left
      (((A.old (S.stored P t)).pseudo u.p).nonneg i j) (by linarith))

theorem covered (hn : 2 ≤ n) (ha : s.n = (n:ℝ))
    (hd : ∀ i j, i ≠ j → s.p (-32000032) ≤ u.d i j) (h : S.Live t) :
    (S.ladder t h).Covered A (S.stored P t) (32 * height α) := by
  intro k hk i j
  have hc := S.compare P t A hn ha hd (D.index k) i j
  rw [D.at_index (show k ≤ D.last from Nat.le_of_lt hk)] at hc
  exact hc

theorem age (hn : 2 ≤ n) (ha : s.n = (n:ℝ))
    (hd : ∀ i j, i ≠ j → s.p (-32000032) ≤ u.d i j) (h : S.Live t)
    (e : α → ℝ) {η : ℝ} (hη : 0 ≤ η)
    (hq : ∀ k, ∀ i ∉ S.support k t, ∀ j ∉ S.support k t,
      |e i - e j| ≤ η * A.direct (D.radius k) i j) (i j : α) :
    |e i - e j| ≤ (2 + (D.last : ℝ) * (3 * (4 + 2 * (32 * height α)))) * η *
      (A.old (S.stored P t)).metric u.p i j := by
  refine (S.ladder t h).age A e η (S.stored P t) (32 * height α) hη ?_ D.upper
    (S.covered P t A hn ha hd h) i j
  intro k hk x hx y hy
  have hh := hq (D.index k) x (mem_compl.mp hx) y (mem_compl.mp hy)
  rw [D.at_index hk] at hh
  exact hh

end Stack
end
end SFM.EpochCounts
