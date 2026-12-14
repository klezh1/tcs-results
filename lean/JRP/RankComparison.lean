module

public import JRP.RankAllocation
public import JRP.Agreement

/-!
Fix an assignment of a public basis before sampling the labels. If all
assigned groups respect their label caps, every subset of this basis is
independent for the hidden rank. A union bound over features and dates
therefore controls the probability of a different rank on one query.
-/

@[expose] public section

namespace JRP.Oracle
open Finset
open scoped Classical
noncomputable section

private theorem bucket_count {q r : ℕ} {S U : Finset Job} {W : Finset ℕ} {l : Placement}
    (hs : S ⊆ jobs q r) (hl : l ∈ labels (jobs q r)) (hu : U ⊆ active W S) :
    U.card = ∑ t ∈ W, (bucket U l t).card := by
  apply card_eq_sum_card_fiberwise (f := l)
  intro j hj
  obtain ⟨hjs, hjw⟩ := mem_filter.mp (hu hj)
  exact hjw ((mem_labels.mp hl).1 j (hs hjs))

theorem secretly_le {q r : ℕ} {S : Finset Job} {l : Placement}
    (hs : S ⊆ jobs q r) (hl : l ∈ labels (jobs q r)) :
    secret q r l S ≤ reference q r S := by
  unfold secret reference
  refine sum_le_sum fun v _ => ?_
  unfold hidPart pubPart
  apply min_le_min_left
  rw [bucket_count hs hl (Subset.refl (active (feature q v) S))]
  exact sum_le_sum fun _ _ => min_le_right _ _

/-- Restricting a fixed assignment to a subset preserves both caps.
Each assigned job is active in the feature that pays for it. -/
private theorem covered_subset {q r : ℕ} {I X : Finset Job} {a : Job → Index} {l : Placement}
    (hi : I ⊆ jobs q r)
    (ha : ∀ j ∈ I, a j ∈ family q ∧ j.1 ⊆ feature q (a j))
    (hc : ∀ v ∈ family q, (I.filter (fun j => a j = v)).card ≤ q*r)
    (hl : l ∈ labels (jobs q r))
    (hfit : ∀ v ∈ family q, ∀ t ∈ feature q v,
      (bucket (I.filter (fun j => a j = v)) l t).card ≤ 4*r)
    (hx : X ⊆ I) : X.card ≤ secret q r l X := by
  have hcount : X.card = ∑ v ∈ family q, (X.filter (fun j => a j = v)).card :=
    card_eq_sum_card_fiberwise (f := a) (fun j hj => (ha j (hx hj)).1)
  rw [hcount]
  unfold secret hidPart
  refine sum_le_sum fun v hv => ?_
  have hgroup := filter_subset_filter (fun j => a j = v) hx
  have hactive : X.filter (fun j => a j = v) ⊆ active (feature q v) X := by
    intro j hj
    obtain ⟨hjx, haj⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨hjx, ?_⟩
    rw [← haj]
    exact (ha j (hx hjx)).2
  refine le_min ((card_le_card hgroup).trans (hc v hv)) ?_
  rw [bucket_count (hx.trans hi) hl hactive]
  refine sum_le_sum fun t ht => le_min ?_ ?_
  · exact (card_le_card (filter_subset_filter _ hgroup)).trans (hfit v hv t ht)
  · exact card_le_card (filter_subset_filter _ hactive)

theorem rank_query_bound {q r : ℕ} (hq : 2 ≤ q) {S : Finset Job} (hs : S ⊆ jobs q r) :
    2^r * countBad (labels (jobs q r)) (rankFee (reference q r))
      (fun l => rankFee (secret q r l)) S ≤
      ((family q).card * calT q) * (labels (jobs q r)).card := by
  obtain ⟨I, a, hi, heq, ha, hc⟩ := assigned_basis (q := q) (r := r) S
  let U (v : Index) := I.filter (fun j => a j = v)
  unfold countBad
  rw [mul_assoc]
  refine union_bound (family q)
    (fun l v => ∃ t ∈ feature q v, 4*r < (bucket (U v) l t).card) ?_ ?_
  · intro l hl hne
    by_contra h
    apply hne
    apply le_antisymm
    · rw [← heq]
      refine card_le_rank (secret_good q r l) hi fun X hx =>
        covered_subset (hi.trans hs) ha hc hl ?_ hx
      exact fun v hv t ht => le_of_not_gt fun hlt => h ⟨v, hv, t, ht, hlt⟩
    · obtain ⟨Y, hy, he⟩ := rank_attain (reference q r) S
      rw [he]
      exact (rank_le (secret q r l) hy).trans
        (Nat.add_le_add_right (secretly_le (hy.trans hs) hl) _)
  · intro v hv
    have hsize : (feature q v).card ≤ calT q := by
      refine (card_le_card (feature_mem hq hv)).trans_eq ?_
      rw [Nat.card_Icc, Nat.add_sub_cancel]
    have hu : U v ⊆ jobs q r := (filter_subset _ _).trans (hi.trans hs)
    refine le_trans ?_ (Nat.mul_le_mul_right _ hsize)
    refine union_bound (feature q v) (fun l t => 4*r < (bucket (U v) l t).card)
      (fun _ _ h => h) ?_
    exact fun t _ => label_tail hq hu (hc v hv) t

end
end JRP.Oracle
