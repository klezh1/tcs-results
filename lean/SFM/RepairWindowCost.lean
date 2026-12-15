module

public import SFM.RepairWindows

/-!
# From exposed mesh sites to a physical window budget

A record is a list of addresses chosen from the public geometry in the
window. A site can represent a profile breakpoint, a path up a merge
tree or a batch of trial calls. Auxiliary data for a particular phase
are kept fixed in the record map. This covers static address families.
Fresh adaptive continuations can use the same enlarged history.
-/

@[expose] public section
namespace SFM.Repair
open Finset Kernels
open scoped Classical
noncomputable section

variable {α K ι : Type*} {Q : Type} [DecidableEq Q]

def requests (J : Finset ℕ) (h r top : ℕ) (x : Layout α K)
    (read : ℕ → (α → Entry K) → Finset Q) : Finset Q :=
  J.biUnion fun j => read j (view top (window h r j) x)

theorem clean_windows {x y : Layout α K} {Z : Finset α} {J T : Finset ℕ}
    {h r top : ℕ} (hx : FixedOff x y Z) (ht : ∀ j ∈ J, (window h r j).lo ≤ top)
    (hc : trace x y Z ⊆ T) (j : ℕ) (hj : j ∈ J) (hn : j ∉ affected J h r T) :
    view top (window h r j) x = view top (window h r j) y := by
  have hd : Disjoint (window h r j).sites T := by
    by_contra hbad
    exact hn (mem_filter.mpr ⟨hj, hbad⟩)
  exact view_eq hx (ht j hj) (hd.mono_right hc)

/-- Per-window estimates come from charging sites individually.
The disjointness of the query sets is unnecessary. -/
theorem site_estimate {q : Finset Q} {F : ℕ → Finset Q} {U : Finset ℕ} {P : ℕ}
    (hcover : q ⊆ U.biUnion F) (hF : ∀ t ∈ U, (F t).card ≤ P) :
    q.card ≤ U.card * P := by
  refine (card_le_card hcover).trans (card_biUnion_le.trans ?_)
  simpa only [nsmul_eq_mul, Nat.cast_id] using sum_le_card_nsmul U _ P hF

/-- If the record is local, the acquired addresses are bounded by
the size of records in the hit windows, not by the number of labels. -/
theorem fresh_windows {x y : Layout α K} {Z : Finset α} {J T : Finset ℕ}
    {h r top : ℕ} (hx : FixedOff x y Z) (ht : ∀ j ∈ J, (window h r j).lo ≤ top)
    (hc : trace x y Z ⊆ T) (read : ℕ → (α → Entry K) → Finset Q)
    (history : List Q) (hpaid : requests J h r top x read ⊆ history.toFinset) :
    (fresh history (requests J h r top y read)).length ≤
      ∑ j ∈ affected J h r T, (read j (view top (window h r j) y)).card := by
  have ha : J ∩ affected J h r T = affected J h r T :=
    inter_eq_right.mpr (filter_subset _ _)
  have hh := changed_addresses J (fun j => view top (window h r j) x)
    (fun j => view top (window h r j) y) read (affected J h r T)
    (clean_windows hx ht hc) history hpaid
  rwa [ha] at hh

/-- The cover may use one interval per mark, even when the corresponding
slab exposes many distinct birth labels. -/
theorem windows_repair {x y : Layout α K} {Z : Finset α} {J : Finset ℕ}
    {h r top P D : ℕ} (hh : 0 < h) (hr : r ≤ h) (hx : FixedOff x y Z)
    (ht : ∀ j ∈ J, (window h r j).lo ≤ top)
    (C : Finset ι) (a b : ι → ℕ)
    (hc : trace x y Z ⊆ C.biUnion fun i => segment (a i) (b i))
    (hd : ∀ i ∈ C, displacement (a i) (b i) ≤ D)
    (read : ℕ → (α → Entry K) → Finset Q)
    (hread : ∀ j ∈ J, (read j (view top (window h r j) y)).card ≤ h * P)
    (history : List Q) (hpaid : requests J h r top x read ⊆ history.toFinset) :
    (fresh history (requests J h r top y read)).length ≤ C.card * (D + 5 * h) * P := by
  refine (fresh_windows hx ht hc read history hpaid).trans ?_
  let W := affected J h r (C.biUnion fun i => segment (a i) (b i))
  have hc' := sum_le_card_nsmul W (fun j => (read j (view top (window h r j) y)).card)
    (h * P) (fun j hj => hread j (mem_filter.mp hj).1)
  rw [nsmul_eq_mul, Nat.cast_id, ← Nat.mul_assoc] at hc'
  exact hc'.trans (Nat.mul_le_mul_right _ (width_cover_le J hh hr C a b hd))

theorem windows_sites {x y : Layout α K} {Z : Finset α} {J : Finset ℕ}
    {h r top P D : ℕ} (hh : 0 < h) (hr : r ≤ h) (hx : FixedOff x y Z)
    (ht : ∀ j ∈ J, (window h r j).lo ≤ top)
    (hd : ∀ i ∈ Z, displacement (x.pos i) (y.pos i) ≤ D)
    (read : ℕ → (α → Entry K) → Finset Q)
    (F : ℕ → ℕ → Finset Q)
    (hcover : ∀ j ∈ J, read j (view top (window h r j) y) ⊆
       (window h r j).sites.biUnion (F j))
    (hF : ∀ j ∈ J, ∀ t ∈ (window h r j).sites, (F j t).card ≤ P)
    (history : List Q) (hpaid : requests J h r top x read ⊆ history.toFinset) :
    (fresh history (requests J h r top y read)).length ≤ Z.card * (D + 5 * h) * (4 * P) := by
  refine windows_repair hh hr hx ht Z x.pos y.pos (Subset.refl _) hd read ?_ history hpaid
  intro j hj
  refine (site_estimate (hcover j hj) (hF j hj)).trans ?_
  exact (Nat.mul_le_mul_right P (window_size hh hr j)).trans_eq (by ring)

/-- Joining the geometric count to a legal policy branch. The final
reply reveals all supported signs, preserving the signal budget. -/
theorem windows_policy {Ω Code R A Y : Type} {S : List Q → Type}
    (M : Problem Ω Code Q A R Y S) {d H : ℕ}
    {x y : Layout α K} {Z : Finset α} {J : Finset ℕ}
    {h r top P D : ℕ} (hh : 0 < h) (hr : r ≤ h) (hx : FixedOff x y Z)
    (ht : ∀ j ∈ J, (window h r j).lo ≤ top)
    (C : Finset ι) (a b : ι → ℕ)
    (hc : trace x y Z ⊆ C.biUnion fun i => segment (a i) (b i))
    (hd : ∀ i ∈ C, displacement (a i) (b i) ≤ D)
    (read : ℕ → (α → Entry K) → Finset Q)
    (hread : ∀ j ∈ J, (read j (view top (window h r j) y)).card ≤ h * P)
    (history : List Q) (hpaid : requests J h r top x read ⊆ history.toFinset)
    (k : R → Policy Q R Y S (extend history (requests J h r top y read)) d H) :
    ∃ q ≤ C.card * (D + 5 * h) * P, ∃ p : R → Policy Q R Y S history (d + q) H,
      (requests J h r top y read ⊆ (extend history (requests J h r top y read)).toFinset) ∧
      ∀ w : Ω, chance M M.prob w (p (lastReply M w history)) =
        chance M M.prob w (k (lastReply M w (extend history (requests J h r top y read)))) := by
  obtain ⟨p, hp⟩ := batch M history (requests J h r top y read) k
  exact ⟨_, windows_repair hh hr hx ht C a b hc hd read hread history hpaid,
    p, extend_contains _ _, hp⟩

end
end SFM.Repair
