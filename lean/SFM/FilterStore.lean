module

public import SFM.FilterUpdate

/-!
# An epoch's stored conditional graphs

The receipt list includes all older crossing insertions. At a retained
world every earlier insertion occurred on the retained event, so its
charge can be read from the list of pairs alone. No bit of the retained
event has to be disclosed to the oracle policy.
-/

@[expose] public section
namespace SFM.FilterSweep
open Finset Movement Resample Information Budget InformationCost FilterEpoch
open scoped Classical
noncomputable section

variable {L Ω : Type*} [Fintype L] [Fintype Ω] {n : ℕ}

/-- The matching and receipt lists may have different lengths. -/
structure Store (L : Type*) [Fintype L] (n : ℕ) where
  cover : Finset L
  data : Levels n → Data cover
  receipts : Levels n → List (L × L)
  included : ∀ l, (data l).outer.Sublist (receipts l)

def start (L : Type*) [Fintype L] (n : ℕ) : Store L n where
  cover := ∅
  data _ := empty _
  receipts _ := []
  included _ := List.Sublist.refl _

structure Sweep (P : Store L n) (d h : L → L → ℝ) where
  exceptions : Extend P.cover d h
  update : ∀ l, Refresh (P.data l) exceptions.next h (unit l)

variable {P : Store L n} {d h : L → L → ℝ}

def plan (P : Store L n) (d h : L → L → ℝ)
    (hd : ∀ i, ¬h i i < d i i / 2) (hs : ∀ i j, h i j = h j i) : Sweep P d h :=
  let E := enlarge P.cover d h hd
  ⟨E, fun l => refresh (P.data l) E.growing hs (unit_pos l).le⟩

namespace Sweep
variable (W : Sweep P d h)

def next : Store L n where
  cover := W.exceptions.next
  data l := (W.update l).next W.exceptions.growing
  receipts l := (W.update l).outer ++ P.receipts l
  included l := List.Sublist.append_left (List.filter_sublist.trans (P.included l)) (W.update l).outer

theorem growing : P.cover ⊆ W.next.cover := W.exceptions.growing

theorem active (l : Levels n) :
    Crossing.Maintained univ W.next.cover h (unit l) (W.next.data l).outer :=
  (W.update l).active

theorem covers (l : Levels n) :
    Crossing.Covers W.next.cover (fun i j => h i j ≤ 5 * unit l) (W.next.data l).inside :=
  (W.update l).covers

theorem regular : ∀ i ∈ univ \ W.next.cover, ∀ j ∈ univ \ W.next.cover, d i j ≤ 2 * h i j :=
  W.exceptions.outside

end Sweep

variable (X : L → Ω → Bool) (s : Scale) (p : Law Ω) (G : Ω → Prop)

def bill (P : Store L n) (x : Ω) (l : Levels n) : ℝ :=
  Crossing.crossing (fun i => X i x) ((P.data l).inside ++ P.receipts l)

def within (P : Store L n) (x : Ω) := ∀ l, bill X P x l ≤ cutoff s * unit l

def shrinkFlag (P : Store L n) (x : Ω) := G x ∧ within X s P x

def Prepared (P : Store L n) : Prop :=
  (∀ x, G x → within X s P x) ∧ ∀ l,
    Crossing.Uses (fun i j => g X p G i j ≤ 4 * unit l) (P.data l).outer

omit [Fintype L] in
theorem g_mono {G G' : Ω → Prop} (hg : ∀ x, G' x → G x) (i j : L) :
    g X p G' i j ≤ g X p G i j := by
  rw [g, g, gap_eq, gap_eq]
  exact prob_mono p.nonneg fun x h => ⟨hg x h.1, h.2⟩

theorem prepared (W : Sweep P d (g X p G)) :
    Prepared X s p (shrinkFlag X s G W.next) W.next := by
  refine ⟨fun _ h => h.2, ?_⟩
  intro l i j he
  exact (g_mono X p (fun _ h => h.1) i j).trans ((W.active l).short i j he).2

variable (μ : Law Ω)

def distance (i j : L) := born μ X (i,j)

omit [Fintype L] in
theorem diagonal (i : L) : ¬ g X p G i i < distance X μ i i / 2 := by
  have he : distance X μ i i = 0 := by simp [distance, born, split, prob, flag]
  rw [he, zero_div]
  exact not_lt.mpr (gap_nonneg _ _ _ p.nonneg)

/-- The canonical plan factors through the two distance tables. -/
def sweep (P : Store L n) : Sweep P (distance X μ) (g X p G) :=
  plan P _ _ (diagonal X p G μ) (g_symm p G)

end
end SFM.FilterSweep
