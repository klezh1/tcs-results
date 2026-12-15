module

public import SFM.InternalPriceTiles
public import SFM.PriceTransportPilot

/-!
# Deterministic addresses for pilot paths

A key records the predecessor set and the two atom labels in their old
order. The same finite alphabet works for every site in every phase
and for both directions of the route. Invalid keys denote a null site.
-/

@[expose] public section
namespace SFM.InternalPrice.PilotRoute
open Finset Interleave PriceTransport
open scoped Classical
noncomputable section

abbrev Key (α ι : Type*) := Finset α × ι × ι

variable {α ι : Type*} [DecidableEq α] (A : ι → Finset α)
  (P : Finset α) (i j : ι)

def Legal (k : Key α ι) :=
  Disjoint (k.1 ∪ A k.2.2) (A k.2.1) ∧ Disjoint (k.1 ∪ A k.2.1) (A k.2.2)

def site (k : Key α ι) : Site α :=
  if h : Legal A k then ⟨k.1, A k.2.1, A k.2.2, h.1, h.2⟩
  else ⟨∅, ∅, ∅, by simp, by simp⟩

theorem site_size {m : ℕ} (ha : ∀ i, (A i).card ≤ m) (k : Key α ι) :
    (site A k).A.card ≤ m ∧ (site A k).B.card ≤ m := by
  unfold site
  split
  · exact ⟨ha _, ha _⟩
  · simp

def flip (k : Key α ι) : Key α ι := (k.1, k.2.2, k.2.1)

theorem legal_flip (k : Key α ι) : Legal A (flip k) ↔ Legal A k := and_comm

theorem site_flip (k : Key α ι) :
    (site A (flip k)).P = (site A k).P ∧
    (site A (flip k)).A = (site A k).B ∧ (site A (flip k)).B = (site A k).A := by
  by_cases h : Legal A k
  · rw [site, site, dite_eq_left ((legal_flip A k).mpr h), dite_eq_left h]
    exact ⟨rfl, rfl, rfl⟩
  · rw [site, site, dite_eq_right (mt (legal_flip A k).mp h), dite_eq_right h]
    exact ⟨rfl, rfl, rfl⟩

theorem amount_flip (f : Finset α → ℝ) (k : Key α ι) :
    (site A (flip k)).amount f = (site A k).amount f := by
  obtain ⟨hp, ha, hb⟩ := site_flip A k
  rw [Site.amount, Site.amount, hp, ha, hb, mass_comm]

def backwards (l : List (Key α ι)) := l.reverse.map flip

theorem reverse_route {l : List (Key α ι)} {u v : List ι}
    (h : Route A (site A) u v l) : Route A (site A) v u (backwards l) := by
  induction h with
  | stop => exact .stop _
  | @step u v w i j k l hp ha hb _ ih =>
    obtain ⟨a,b,c⟩ := site_flip A k
    simp only [backwards, List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
    exact ih.trans (.step (a.trans hp) (b.trans hb) (c.trans ha) (.stop _))

theorem reverse_at {l : List (Key α ι)} {u v : List ι}
    (h : AtPrefix A (site A) P u v l) : AtPrefix A (site A) P v u (backwards l) :=
  fun pre post hp => reverse_route A (h pre post hp)

/-- Move one trailing label to the right, crossing a selected list. -/
def shift : Finset α → List ι → List (Key α ι)
  | _, [] => []
  | Q, k :: l => (Q, i, k) :: shift (Q ∪ A k) l

/-- Stable promotion, recursively promoting the tail before moving an
unselected head to the right through all promoted labels. -/
def separate (m : ι → Bool) : Finset α → List ι → List (Key α ι)
  | _, [] => []
  | Q, k :: l => separate m (Q ∪ A k) l ++ if m k then [] else shift A k Q (l.filter m)

/-- Each parent can be refined in the order of the unrefined list. -/
def phase (m : ι → Bool) : Finset α → List (List ι) → List (Key α ι)
  | _, [] => []
  | Q, w :: ws => separate A m Q w ++ phase m (Q ∪ cover A w) ws

/-- Apply the first n stable phases. -/
def stages (p : Pilot ι) (u : List ι) : ℕ → List (Key α ι)
  | 0 => []
  | k+1 => stages p u k ++ phase A (p.mask k) P (Path.state p.mask u k)

def path (p : Pilot ι) (u v : List ι) :=
  stages A P p u p.len ++ backwards (stages A P p v p.len)

end
end SFM.InternalPrice.PilotRoute
