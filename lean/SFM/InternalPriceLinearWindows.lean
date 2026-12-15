module

public import SFM.InternalPricePilotRoute
public import SFM.InternalPriceTelescoping

/-!
# Adding local coordinate changes over activated windows

Every candidate block permutes its original atom list. Earlier choices
preserve the ground set at every block boundary. Hence linear price
identities at measured prefixes add to the global identity, even when
the local ledger is a sum of overlapping rectangle terms.
-/

@[expose] public section
namespace SFM.InternalPrice
open Finset Interleave SampleGrid PriceTransport Slab
open scoped Classical
noncomputable section

namespace Pieces
variable {α ι W K β : Type*} [DecidableEq α] [DecidableEq W]
  (A : ι → Finset α) (old new : W → List ι) (ls : List W)

def start (w : W) := before (fun z => cover A (old z)) ls w

theorem start_exists (w : W) : ∃ l, cover A l = start A old ls w := by
  unfold start
  induction ls with
  | nil => exact ⟨[],rfl⟩
  | cons z ls ih =>
    rw [before]
    split
    · exact ⟨[],rfl⟩
    · obtain ⟨l, hl⟩ := ih
      exact ⟨old z ++ l, by rw [cover_append,hl]⟩

omit [DecidableEq W] in
theorem perm (h : ∀ w, (new w).Perm (old w)) (a : W → Bool) :
    (applied old new ls a).Perm (ls.flatMap old) := by
  unfold applied
  induction ls with
  | nil => exact .nil
  | cons w ls ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    refine List.Perm.append ?_ ih
    cases ha : a w
    · exact .refl _
    · exact h w

variable [LinearOrder β] [Fintype K] (r : α ↪ β) (f : Finset α → ℝ) (x : α)
  (S : K → Site α) (path : W → List K)

def localChange (w : W) (P : Finset α) : Prop :=
  ∑ k, visits (path w) k * (S k).change r f x =
    scan A (fun Q i => onAtom r f Q (A i) x) P (new w) -
    scan A (fun Q i => onAtom r f Q (A i) x) P (old w)

theorem sum_changes (a : W → Bool) (P : Finset α) (hl : ls.Nodup)
    (hp : ∀ w, (new w).Perm (old w))
    (hs : ∀ w ∈ ls, localChange A old new r f x S path w (P ∪ start A old ls w)) :
    ∑ k, visits (active ls path a) k * (S k).change r f x =
      scan A (fun Q i => onAtom r f Q (A i) x) P (applied old new ls a) -
      scan A (fun Q i => onAtom r f Q (A i) x) P (ls.flatMap old) := by
  induction ls generalizing P with
  | nil => simp [active, applied, visits, scan]
  | cons w l ih =>
    obtain ⟨hw, hl⟩ := List.nodup_cons.mp hl
    have ht := ih (P ∪ cover A (old w)) hl (by
      intro z hz
      have hn : w ≠ z := by rintro rfl; exact hw hz
      simpa only [start, before, hn, ↓reduceIte, union_assoc] using
        hs z (List.mem_cons_of_mem _ hz))
    have hh := hs w List.mem_cons_self
    simp only [localChange, start, before, ↓reduceIte, union_empty] at hh
    change (∑ k, visits ((if a w then path w else []) ++ active l path a) k *
        (S k).change r f x) =
      scan A _ P ((if a w then new w else old w) ++ applied old new l a) -
      scan A _ P (old w ++ l.flatMap old)
    simp only [visits_append, add_mul, sum_add_distrib, ht, scan_append]
    cases ha : a w with
    | true =>
      simp only [↓reduceIte, hh, Path.cover_perm A (hp w)]
      ring
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, visits, zero_mul, sum_const_zero]
      ring

end Pieces
end
end SFM.InternalPrice
