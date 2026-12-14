module

public import JRP.Upper.Paths
public import JRP.Upper.Paid

/-!
# Rounding a short calendar

Unless some event emits a full unit for a row, every fork discards
less than one unit on its smaller side and every leaf holds less than
two units. Thus a row of mass at least the height plus two can be
served at a full emission.
-/

@[expose] public section

namespace JRP.Upper
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {x : Table ι} {h K : ℕ}

private theorem short_event {i : ι} (hx : (h+2)*K ≤ total (2^h) x i) :
    ∃ d c, d ≤ h ∧ c < 2^d ∧ K ≤ emit h K x d c i := by
  by_contra hn
  have small (d c : ℕ) (hd : d ≤ h) (hc : c < 2^d) : emit h K x d c i < K :=
    lt_of_not_ge fun he => hn ⟨d, c, hd, hc, he⟩
  have bound (r d c : ℕ) (hd : d + r = h) (hc : c < 2^d) :
      mass x (cell h d c) i < (r+2)*K := by
    induction r generalizing d c with
    | zero =>
      simp only [Nat.add_zero] at hd
      subst d
      have he := small h c le_rfl hc
      simp only [emit, lt_self_iff_false, ite_false, excess] at he
      simp only [cell_leaf, mass, sum_singleton]
      omega
    | succ r ih =>
      have hlt : d < h := by omega
      have he := small d c hlt.le hc
      simp only [emit, ite_eq_left hlt, excess, Pi.add_apply, node, cap] at he
      have hc' : 2*c+1 < 2^(d+1) := by rw [Nat.pow_succ']; omega
      have hl := ih (d+1) (2*c) (by omega) (by omega)
      have hr := ih (d+1) (2*c+1) (by omega) hc'
      rw [mass_split hlt, Nat.succ_mul (r+2) K]
      omega
  have hh := bound h 0 0 (by omega) (by simp)
  rw [cell_root] at hh
  exact (not_lt_of_ge hx) hh

private theorem short_legal {i : ι} {lo hi d c : ℕ}
    (hs : ∀ t < 2^h, 0 < x t i → lo ≤ t ∧ t ≤ hi)
    (hd : d ≤ h) (hc : c < 2^d) (he : 0 < emit h K x d c i) :
    site h d c < 2^h ∧ lo ≤ site h d c ∧ site h d c ≤ hi := by
  rcases lt_or_eq_of_le hd with hlt | heq
  · obtain ⟨⟨a, ha, hpa⟩, ⟨b, hb, hpb⟩⟩ := emit_children hlt he
    have hsub := cell_sub hlt.le hc
    rw [cell_union hlt] at hsub
    have ha' := mem_range.mp (hsub (mem_union_left _ ha))
    have hb' := mem_range.mp (hsub (mem_union_right _ hb))
    have hl := (hs a ha' hpa).1
    have hr := (hs b hb' hpb).2
    have hleft := (cell_mem.mp ha).2
    have hright : cut h d c ≤ b := (cell_mem.mp hb).1
    have hcut := left_child_end h d c
    rw [site, ite_eq_left hlt]
    omega
  · subst d
    simp only [emit, lt_self_iff_false, ite_false, excess] at he
    rw [site, ite_eq_right (lt_irrefl h)]
    exact ⟨hc, hs c hc (by omega)⟩

variable [Fintype ι] [DecidableEq ι] {σ : Type*} {g : σ → Series ι} {A : Finset ι}

/-- Choose a legal event for each row before evaluating any of the prices. -/
theorem short_round {lo hi : ι → ℕ} (hg : ∀ p, Chrono (g p)) (hK : 0 < K)
    (hx : ∀ i ∈ A, (h+2)*K ≤ total (2^h) x i)
    (hs : ∀ i ∈ A, ∀ t < 2^h, 0 < x t i → lo i ≤ t ∧ t ≤ hi i) :
    ∃ z : ι → ℕ, (∀ i ∈ A, z i < 2^h ∧ lo i ≤ z i ∧ z i ≤ hi i) ∧
        ∀ p, K * paid (2^h) (g p) A z ≤ frac (2^h) (g p) x := by
  let S : Finset ((_ : ℕ) × ℕ) := (range (h+1)).sigma fun d => range (2^d)
  let dst (a : (_ : ℕ) × ℕ) := site h a.1 a.2
  let v (a : (_ : ℕ) × ℕ) := emit h K x a.1 a.2
  have full (i : ι) (hiA : i ∈ A) : ∃ a ∈ S, K ≤ v a i := by
    obtain ⟨d, c, hd, hc, he⟩ := short_event (hx i hiA)
    exact ⟨⟨d, c⟩, mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hd), mem_range.mpr hc⟩, he⟩
  let pick (i : ι) := if hiA : i ∈ A then Classical.choose (full i hiA) else ⟨0, 0⟩
  have hp (i : ι) (hiA : i ∈ A) : pick i ∈ S ∧ K ≤ v (pick i) i := by
    simp only [pick, dite_eq_left hiA]
    exact Classical.choose_spec (full i hiA)
  refine ⟨fun i => dst (pick i), ?_, ?_⟩
  · intro i hiA
    obtain ⟨ha, he⟩ := hp i hiA
    obtain ⟨hd, hc⟩ := mem_sigma.mp ha
    exact short_legal (hs i hiA) (Nat.le_of_lt_succ (mem_range.mp hd))
      (mem_range.mp hc) (hK.trans_le he)
  · intro p
    apply le_trans (paid_charges (hg p) K S dst v fun i hiA =>
      ⟨pick i, (hp i hiA).1, (hp i hiA).2, rfl⟩)
    unfold S
    rw [sum_sigma]
    exact tree_price (hg p) h K x

end
end JRP.Upper
