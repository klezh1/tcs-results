module

public import SFM.InternalPricePilotMoves

/-!
# Joining two stable pilots by their common terminal order

Agreement within tiles is needed for the actual arrays, even though
the price identity on a projected quotient only needs agreement of
the final labels. With this hypothesis the route of individual atoms
can be joined without charging a further permutation inside a tile.
-/

@[expose] public section
namespace SFM.InternalPrice.PilotRoute
open Finset Interleave PriceTransport
open scoped Classical
noncomputable section

variable {α ι T : Type*} [DecidableEq α] (A : ι → Finset α)
  (P : Finset α) (p : Pilot ι)
  {u v : List ι}

theorem phase_at (m : ι → Bool) (ws : List (List ι))
    (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (h : ws.flatten.Nodup) (hp : Disjoint P (cover A ws.flatten)) :
    AtPrefix A (site A) P ws.flatten (Pass.split ws m).flatten (phase A m P ws) := by
  rw [Pass.flatten_split]
  induction ws generalizing P with
  | nil => exact .stop
  | cons w ws ih =>
    rw [List.flatten_cons] at hp h ⊢
    obtain ⟨hw,ht,_⟩ := List.nodup_append.mp h
    rw [cover_append, disjoint_union_right] at hp
    exact (separate_at A ha P m w hw hp.1).append
      (ih _ ht (disjoint_union_left.mpr ⟨hp.2, cross_disjoint A ha h⟩))

theorem stages_at (l : ℕ) (hu : u.Nodup)
    (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (hp : Disjoint P (cover A u)) :
    AtPrefix A (site A) P u (Path.state p.mask u l).flatten (stages A P p u l) := by
  induction l with
  | zero => rw [Path.start]; exact .stop
  | succ l ih =>
    exact ih.trans (phase_at A P (p.mask l) _ ha (Path.nodup p.mask u hu l)
      (by rw [Path.cover_perm A (Path.perm p.mask u l)]; exact hp))

variable [DecidableEq T] (tile : ι → T)

theorem terminal_eq (hperm : u.Perm v) (hs : Path.Separates p.mask u tile p.len)
    (hw : Path.Within tile u v) :
    Path.state p.mask u p.len = Path.state p.mask v p.len := by
  have hcell {a b : List ι} (ha : a ∈ Path.state p.mask u p.len)
      (hc : Path.Common u v a b) : a = b := by
    have he := hc.perm hperm
    rcases a with _ | ⟨i,l⟩
    · exact List.Perm.nil_eq he
    have hall (k : ι) (hk : k ∈ i :: l) : (tile k == tile i) = true :=
      beq_iff_eq.mpr (hs k (Path.mem p.mask u ha hk) i
        (Path.mem p.mask u ha List.mem_cons_self) (Path.agree p.mask u ha hk List.mem_cons_self))
    have h₁ := List.filter_eq_self.mpr hall
    have h₂ := List.filter_eq_self.mpr (fun k hk => hall k (he.mem_iff.mpr hk))
    rw [← h₁, ← h₂]
    obtain ⟨t, ht, rfl⟩ := hc
    rw [ht, List.filter_filter, List.filter_filter]
    simpa only [List.filter_filter, Bool.and_comm] using congrArg (List.filter t) (hw (tile i))
  have aux {a b : List (List ι)} (h : List.Forall₂ (Path.Common u v) a b)
      (hsub : a ⊆ Path.state p.mask u p.len) : a = b := by
    induction h with
    | nil => rfl
    | cons e _ ih =>
      exact congrArg₂ List.cons (hcell (hsub List.mem_cons_self) e)
        (ih fun _ hx => hsub (List.mem_cons_of_mem _ hx))
  exact aux (Path.paired p.mask u v p.len) (List.Subset.refl _)

theorem route (hu : u.Nodup) (hperm : u.Perm v) (hs : Path.Separates p.mask u tile p.len)
    (hw : Path.Within tile u v)
    (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (hp : Disjoint P (cover A u)) :
    AtPrefix A (site A) P u v (path A P p u v) := by
  have h₁ := stages_at A P p p.len hu ha hp
  have h₂ := stages_at A P p p.len (hperm.nodup_iff.mp hu) ha
    (by rw [← Path.cover_perm A hperm]; exact hp)
  rw [terminal_eq p tile hperm hs hw] at h₁
  exact h₁.trans (reverse_at A P h₂)

end
end SFM.InternalPrice.PilotRoute
