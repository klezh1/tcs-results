module

public import JRP.Upper.Paid

/-!
Assembly of schedules with one budget per price sequence. Every choice
of dates is shared across all prices, including for an infinite family.
The covered sets may overlap, since serving a request once suffices.
-/

@[expose] public section
namespace JRP.Upper
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {σ : Type*} {T K : ℕ} {A B C : Finset ι} {g : σ → Series ι}
    {P : ι → ℕ → Prop} {L M : σ → ℕ}

/-- On the active rows, select a date meeting a prescribed condition. -/
theorem date_choice (h : ∀ i ∈ A, ∃ t : ℕ, P i t) :
    ∃ z : ι → ℕ, ∀ i ∈ A, P i (z i) := by
  have H (i : ι) : ∃ t : ℕ, i ∈ A → P i t := by
    by_cases hi : i ∈ A
    · obtain ⟨t, ht⟩ := h i hi
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun hi' => False.elim (hi hi')⟩
  exact ⟨fun i => (H i).choose, fun i => (H i).choose_spec⟩

/-- A single feasible assignment must respect every budget simultaneously. -/
def Serves (T K : ℕ) (g : σ → Series ι) (A : Finset ι)
    (P : ι → ℕ → Prop) (L : σ → ℕ) : Prop :=
  ∃ z : ι → ℕ, (∀ i ∈ A, z i < T ∧ P i (z i)) ∧ ∀ p, K * paid T (g p) A z ≤ L p

theorem Serves.more (h : Serves T K g A P L) (hle : ∀ p, L p ≤ M p) :
    Serves T K g A P M := by
  obtain ⟨z, hz, he⟩ := h
  exact ⟨z, hz, fun p => (he p).trans (hle p)⟩

variable [DecidableEq ι]

theorem serves_union (hg : ∀ p, Chrono (g p)) (hB : Serves T K g B P L)
    (hC : Serves T K g C P M) (hc : ∀ i ∈ A, i ∈ B ∨ i ∈ C) :
    Serves T K g A P (fun p => L p + M p) := by
  obtain ⟨x, hx, hpx⟩ := hB
  obtain ⟨y, hy, hpy⟩ := hC
  let z (i : ι) := if i ∈ B then x i else y i
  have hs (i : ι) (hi : i ∈ A) :
      (i ∈ B ∧ x i = z i) ∨ (i ∈ C ∧ y i = z i) := by
    by_cases hb : i ∈ B
    · exact .inl ⟨hb, (ite_eq_left hb).symm⟩
    · exact .inr ⟨(hc i hi).resolve_left hb, (ite_eq_right hb).symm⟩
  refine ⟨z, ?_, ?_⟩
  · intro i hi
    rcases hs i hi with ⟨hb, e⟩ | ⟨hc, e⟩
    · rw [← e]
      exact hx i hb
    · rw [← e]
      exact hy i hc
  · intro p
    apply le_trans (Nat.mul_le_mul_left _ (paid_join (hg p) hs))
    rw [Nat.mul_add]
    exact Nat.add_le_add (hpx p) (hpy p)

theorem serves_collect {α : Type} (hg : ∀ p, Chrono (g p)) (S : Finset α)
    (B : α → Finset ι) (C : α → σ → ℕ)
    (hc : ∀ i ∈ A, ∃ a ∈ S, i ∈ B a)
    (hs : ∀ a ∈ S, Serves T K g (B a) P (C a)) :
    Serves T K g A P (fun p => ∑ a ∈ S, C a p) := by
  have hsol (a : α) : ∃ z : ι → ℕ, a ∈ S →
      (∀ i ∈ B a, z i < T ∧ P i (z i)) ∧ ∀ p, K * paid T (g p) (B a) z ≤ C a p := by
    by_cases ha : a ∈ S
    · obtain ⟨z, hz⟩ := hs a ha
      exact ⟨z, fun _ => hz⟩
    · exact ⟨fun _ => 0, fun ha' => False.elim (ha ha')⟩
  let w (a : α) := (hsol a).choose
  have hw a (ha : a ∈ S) : (∀ i ∈ B a, w a i < T ∧ P i (w a i)) ∧
      ∀ p, K * paid T (g p) (B a) (w a) ≤ C a p := (hsol a).choose_spec ha
  have hx (i : ι) (hi : i ∈ A) : ∃ t, ∃ a ∈ S, i ∈ B a ∧ w a i = t := by
    obtain ⟨a, ha, hab⟩ := hc i hi
    exact ⟨_, a, ha, hab, rfl⟩
  obtain ⟨z, hz⟩ := date_choice hx
  refine ⟨z, ?_, ?_⟩
  · intro i hi
    obtain ⟨a, ha, hab, e⟩ := hz i hi
    rw [← e]
    exact (hw a ha).1 i hab
  · intro p
    have hp : paid T (g p) A z ≤ ∑ a ∈ S, paid T (g p) (B a) (w a) := by
      let W (p : α × ℕ) := crew (B p.1) (w p.1) p.2
      unfold paid
      rw [← sum_product']
      apply paid_cover (hg p) _ Prod.snd W
      intro i hi
      obtain ⟨a, ha, hab, e⟩ := hz i hi
      exact ⟨(a, w a i), mem_product.mpr ⟨ha, mem_range.mpr ((hw a ha).1 i hab).1⟩,
        mem_filter.mpr ⟨hab, rfl⟩, e⟩
    apply le_trans (Nat.mul_le_mul_left K hp)
    rw [mul_sum]
    exact sum_le_sum fun a ha => (hw a ha).2 p

theorem serves_map {U : ℕ} {Q : ι → ℕ → Prop} (hg : ∀ p, Chrono (g p)) (e : ℕ → ℕ)
    (hs : Serves U K (fun p t => g p (e t)) A Q L)
    (he : ∀ i ∈ A, ∀ t < U, Q i t → e t < T ∧ P i (e t)) : Serves T K g A P L := by
  obtain ⟨z, hz, hp⟩ := hs
  exact ⟨fun i => e (z i), fun i hi => he i hi _ (hz i hi).1 (hz i hi).2,
    fun p => le_trans (Nat.mul_le_mul_left K (paid_map (hg p) U e
      (fun i hi => (hz i hi).1))) (hp p)⟩

theorem serves_column [Fintype ι] {x : Table ι} (hg : ∀ p, Chrono (g p))
    (h : ∀ i ∈ A, ∃ t < T, P i t ∧ K ≤ x t i) :
    Serves T K g A P (fun p => frac T (g p) x) := by
  obtain ⟨z, hz⟩ := date_choice h
  refine ⟨z, fun i hi => ⟨(hz i hi).1, (hz i hi).2.1⟩, ?_⟩
  intro p
  exact paid_charges (hg p) K (range T) id x fun i hi =>
    ⟨z i, mem_range.mpr (hz i hi).1, (hz i hi).2.2, rfl⟩

end
end JRP.Upper
