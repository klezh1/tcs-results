module

public import SFM.RepairAdaptive

/-!
# Installing one additional support across a fold

A name is a window and a merge node in that window. Only windows
containing a member of the new support are requested. An exterior
boundary costs one ancestor path in such a window. Charge this cost
to any one supported occupant. Each support member is charged in
at most two windows, including boundary ties.
-/

@[expose] public section
namespace SFM.Repair
open Finset Kernels PolicyTrace MeasuredSample
open scoped Classical
noncomputable section

abbrev Name := ℕ × Node

def names (J : Finset ℕ) (U : ℕ → Finset Node) : Finset Name :=
  J.biUnion fun j => (U j).image fun u => (j,u)

theorem mem_names {J : Finset ℕ} {U : ℕ → Finset Node} {j : ℕ} {u : Node} :
    (j,u) ∈ names J U ↔ j ∈ J ∧ u ∈ U j := by
  simp [names]

theorem names_card (J : Finset ℕ) (U : ℕ → Finset Node) :
    (names J U).card ≤ ∑ j ∈ J, (U j).card :=
  card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)

variable {α E T : Type}

def occupied (J : Finset ℕ) (Z : Finset α) (p : α → ℕ) (h r : ℕ) : Finset ℕ :=
  J.filter fun j => (localSet Z p (window h r j)).Nonempty

def installNodes (U : ℕ → Finset Node) (L : ℕ) (cuts : ℕ → Finset ℕ)
    (Z : Finset α) (p : α → ℕ) (h r j : ℕ) : Finset Node :=
  U j ∩ paths L (sparseSites p (window h r j) Z (cuts j))

def installList (J : Finset ℕ) (U : ℕ → Finset Node) (L : ℕ) (cuts : ℕ → Finset ℕ)
    (Z : Finset α) (p : α → ℕ) (h r : ℕ) : Finset Name :=
  names (occupied J Z p h r) (installNodes U L cuts Z p h r)

theorem install_count (J : Finset ℕ) (U : ℕ → Finset Node) (L : ℕ)
    {cuts : ℕ → Finset ℕ} {M h r : ℕ} (hr : 2 * r < h)
    (Z : Finset α) (p : α → ℕ) (hc : ∀ j ∈ occupied J Z p h r, (cuts j).card ≤ M) :
    (installList J U L cuts Z p h r).card ≤ 2 * Z.card * (M + 1) * (L + 1) := by
  let W := occupied J Z p h r
  let K := fun j => (localSet Z p (window h r j)).card
  have hb (j : ℕ) (hj : j ∈ W) :
      (installNodes U L cuts Z p h r j).card ≤ K j * (M + 1) * (L + 1) := by
    have hk : 0 < K j := card_pos.mpr (mem_filter.mp hj).2
    refine (card_le_card inter_subset_right).trans ((paths_card _ _).trans ?_)
    apply Nat.mul_le_mul_right
    refine (sparseSites_card _ _ _ _).trans ?_
    change K j + _ ≤ _
    rw [Nat.mul_succ, Nat.add_comm (K j)]
    exact Nat.add_le_add_right ((hc j hj).trans (Nat.le_mul_of_pos_left M hk)) _
  refine (names_card W _).trans ((sum_le_sum hb).trans ?_)
  rw [← sum_mul, ← sum_mul]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (sum_localSet W hr Z p))

/-- The number of currently touched nodes cannot exceed that of the
whole active tree, even when many tiny atoms are supported at one tie. -/
theorem install_window_count {h r j L : ℕ} (hh : 0 < h) (hr : r ≤ h)
    (U : ℕ → Finset Node) (cuts : ℕ → Finset ℕ)
    (Z : Finset α) (p : α → ℕ)
    (hU : U j ⊆ paths L (window h r j).sites) :
    (installNodes U L cuts Z p h r j).card ≤
      min ((localSet Z p (window h r j)).card + (cuts j).card) (4 * h) * (L + 1) := by
  rw [min_mul_of_nonneg _ _ (Nat.zero_le _)]
  refine le_min ?_ ?_
  · exact (card_le_card inter_subset_right).trans ((paths_card _ _).trans
      (Nat.mul_le_mul_right _ (sparseSites_card _ _ _ _)))
  exact (card_le_card (inter_subset_left.trans hU)).trans ((paths_card _ _).trans
    (Nat.mul_le_mul_right _ (window_size hh hr j)))

/-- All of these keys are public. The slot masks can change from one
window to the next, even if their underlying position lists overlap. -/
def baseline (p : α → ℕ) (h r : ℕ) (C : ℕ → α → ℕ) (key : ℕ → α → T)
    (u : Name) : Relations α := common p (window h r u.1) (C u.1) (key u.1) u.2

def enriched (p : α → ℕ) (h r : ℕ) (C : ℕ → α → ℕ) (key : ℕ → α → T)
    (Y add : ℕ → α → ℕ) (extra : ℕ → α → E) (u : Name) : Relations α :=
  augmented p (window h r u.1) (C u.1) (key u.1) (Y u.1) (add u.1) (extra u.1) u.2

theorem install_unchanged {J : Finset ℕ} {U : ℕ → Finset Node}
    {L h r : ℕ} {cuts : ℕ → Finset ℕ} {Z : Finset α} {p : α → ℕ}
    {Y add : ℕ → α → ℕ} {extra : ℕ → α → E} (C : ℕ → α → ℕ) (key : ℕ → α → T)
    (hL : ∀ j ∈ J, ∀ u ∈ U j, u.1 ≤ L)
    (he : ∀ j ∈ occupied J Z p h r, Exterior p (window h r j) Z (cuts j)
      (Y j) (add j) (extra j)) :
    ∀ i ∈ names (occupied J Z p h r) U, i ∉ installList J U L cuts Z p h r →
      baseline p h r C key i = enriched p h r C key Y add extra i := by
  rintro ⟨j,u⟩ hu hn
  obtain ⟨hj, hu'⟩ := mem_names.mp hu
  apply preserve_relations _ _ (he j hj)
  refine missed_path (hL j (mem_filter.mp hj).1 u hu') ?_
  exact fun hp => hn (mem_names.mpr ⟨hj, mem_inter.mpr ⟨hu', hp⟩⟩)

variable {Q R Ω Code A B : Type} {S : List Q → Type} {q b : ℕ}

/-- Use all common shifts already installed. The builder acquires a
single new merge or tie at an affected node. The choice of policy
does not use the actual input, the record checks or latent flags. -/
theorem install_support {ε : ℝ} (hε : 0 ≤ ε) (build : Builder Name Q R B S q b)
    (P : Problem Ω Code Q A R (Name → B) S) (J : Finset ℕ) (U : ℕ → Finset Node)
    {cuts : ℕ → Finset ℕ} {M L h r : ℕ} (hr : 2 * r < h) (Z : Finset α) (p : α → ℕ)
    (hc : ∀ j ∈ occupied J Z p h r, (cuts j).card ≤ M)
    (C : ℕ → α → ℕ) (key : ℕ → α → T)
    (Y add : ℕ → α → ℕ) (extra : ℕ → α → E)
    (hL : ∀ j ∈ J, ∀ u ∈ U j, u.1 ≤ L)
    (he : ∀ j ∈ occupied J Z p h r, Exterior p (window h r j) Z (cuts j)
      (Y j) (add j) (extra j))
    (history : List Q) (old : Name → B) :
    let W := names (occupied J Z p h r) U
    let N := 2 * Z.card * (M + 1) * (L + 1)
    let x := baseline p h r C key
    let y := enriched p h r C key Y add extra
    ∃ t : Policy Q R (Name → B) S history (q * N) (b * N),
      ∀ (w : Ω) (check : Name → Relations α → B → Prop)
        (needs : Name → Relations α → B → Finset Q),
      (∀ i, ready W check needs x i history (old i)) →
      (∀ i ∈ installList J U L cuts Z p h r,
        ∀ k, history ⊆ k → risk build P w (ready W check needs y) i k ≤ ε) →
      (trial P w t).mean (bad (ready W check needs y) history) ≤ (N : ℝ) * ε := by
  intro W N x y
  let dirty := installList J U L cuts Z p h r
  have hn : dirty.card ≤ N := install_count J U L hr Z p hc
  have hd := Nat.mul_le_mul_left q hn
  have hb := Nat.mul_le_mul_left b hn
  refine ⟨widen (rebuild build dirty.toList history old)
    (by simpa only [length_toList] using hd) (by simpa only [length_toList] using hb), ?_⟩
  intro w check needs hcache hf
  exact refresh hε build P w W dirty x y check needs (install_unchanged C key hL he)
    history old hcache hf hd hb hn

end
end SFM.Repair
