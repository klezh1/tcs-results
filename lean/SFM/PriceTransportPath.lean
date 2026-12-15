module

public import SFM.PriceTransportPass

/-!
# Stable refinement paths on two different orders

The same masks split both orders. Corresponding parents consist of
the same labels, perhaps interleaved differently. Their terminal
contributions therefore agree in projection, and agree even with
actual endpoints when corresponding tiles had the same internal
order. A full-cut width observed once applies to every path.
-/

@[expose] public section
namespace SFM.PriceTransport.Path

open Finset Interleave Pass
open scoped Classical
noncomputable section

variable {α ι I T : Type*}
variable (m : ℕ → ι → Bool) (u : List ι)

def state : ℕ → List (List ι)
  | 0 => [u]
  | n+1 => Pass.split (state n) (m n)

@[simp] theorem start : (state m u 0).flatten = u := by simp [state]

theorem step_perm (ws : List (List ι)) (p : ι → Bool) :
    (Pass.split ws p).flatten.Perm ws.flatten := by
  rw [flatten_split]
  induction ws with
  | nil => exact .nil
  | cons w ws ih =>
    rw [List.flatMap_cons, List.flatten_cons]
    exact (List.filter_append_perm p w).append ih

theorem perm (n : ℕ) : (state m u n).flatten.Perm u := by
  induction n with
  | zero => rw [start]
  | succ n ih => exact (step_perm _ _).trans ih

theorem nodup (hu : u.Nodup) (n : ℕ) : (state m u n).flatten.Nodup :=
  (perm m u n).nodup_iff.mpr hu

theorem mem {n : ℕ} {w : List ι} (hw : w ∈ state m u n) {i : ι} (hi : i ∈ w) : i ∈ u :=
  (perm m u n).mem_iff.mp (List.mem_flatten.mpr ⟨w,hw,hi⟩)

/-- All bits already processed must coincide in any one parent. -/
theorem agree {n : ℕ} {w : List ι} (hw : w ∈ state m u n) {i j : ι} (hi : i ∈ w) (hj : j ∈ w)
    (k : ℕ) (hk : k < n) : m k i = m k j := by
  induction n generalizing w with
  | zero => omega
  | succ n ih =>
    rw [state, Pass.split] at hw
    obtain ⟨v,hv,h⟩ := List.mem_flatMap.mp hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · obtain ⟨hi, hm⟩ := List.mem_filter.mp hi
      obtain ⟨hj, hn⟩ := List.mem_filter.mp hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hk | rfl
      · exact ih hv hi hj hk
      · rw [hm,hn]
    · obtain ⟨hi, hm⟩ := List.mem_filter.mp hi
      obtain ⟨hj, hn⟩ := List.mem_filter.mp hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hk | rfl
      · exact ih hv hi hj hk
      · simp only [Bool.not_eq_true'] at hm hn
        rw [hm,hn]

def Common (u v a b : List ι) := ∃ p, a = u.filter p ∧ b = v.filter p

theorem Common.filter {u v a b : List ι} (h : Common u v a b) (p : ι → Bool) :
    Common u v (a.filter p) (b.filter p) := by
  obtain ⟨q,rfl,rfl⟩ := h
  exact ⟨_, List.filter_filter, List.filter_filter⟩

theorem Common.perm {u v a b : List ι} (h : Common u v a b) (hu : u.Perm v) : a.Perm b := by
  obtain ⟨q,rfl,rfl⟩ := h
  exact hu.filter q

theorem paired (v : List ι) (n : ℕ) :
    List.Forall₂ (Common u v) (state m u n) (state m v n) := by
  induction n with
  | zero =>
    exact .cons ⟨fun _ => true, by simp, by simp⟩ .nil
  | succ n ih =>
    rw [state, state, Pass.split, Pass.split]
    generalize state m u n = ws, state m v n = xs at ih ⊢
    induction ih with
    | nil => exact .nil
    | cons h _ ih =>
      exact .cons (h.filter _) (.cons (h.filter _) ih)

variable [DecidableEq α] (A : ι → Finset α) (P : Finset α)

theorem cover_perm {a b : List ι} (h : a.Perm b) : cover A a = cover A b := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [cover, ih]
  | swap i j t => simp only [cover, union_left_comm (A j) (A i)]
  | trans _ _ i j => exact i.trans j

/-- Calibrating the cut in the original order is sufficient. -/
theorem volume_eq {v : List ι} (hu : v.Perm u) (n : ℕ) (f : Finset α → ℝ) :
    volume A P (state m v n) (m n) f = volume A P [u] (m n) f := by
  have h : (state m v n).flatten.Perm [u].flatten := by
    simpa using (perm m v n).trans hu
  rw [volume, volume, front, back, front, back, cover_perm A (h.filter (m n)),
    cover_perm A (h.filter (fun i => !m n i))]

variable [DecidableEq I] (π : ι → I) (f : Finset α → ℝ) (i : I)

private theorem one_parent {a b : List ι} (h : a.Perm b)
    (hp : a = b ∨ ∀ j ∈ a, ∀ k ∈ a, π j = π k) :
    coordinate A P π f a i = coordinate A P π f b i := by
  rcases hp with rfl | hp
  · rfl
  unfold coordinate
  by_cases hhit : ∃ j ∈ a, i = π j
  · obtain ⟨j,hj,rfl⟩ := hhit
    rw [scan_price_one A f P (fun k hk => ite_eq_left (hp j hj k hk)),
      scan_price_one A f P (fun k hk => ite_eq_left (hp j hj k (h.mem_iff.mpr hk))),
      cover_perm A h]
  · have hn (k : ι) (hk : k ∈ a) : i ≠ π k := fun e => hhit ⟨k,hk,e⟩
    rw [scan_eq_zero A P (fun Q k hk => by simp [price, hn k hk]),
      scan_eq_zero A P (fun Q k hk => by simp [price, hn k (h.mem_iff.mpr hk)])]

private theorem paired_price {u v : List ι} (hu : u.Perm v)
    {ws xs : List (List ι)} (hc : List.Forall₂ (Common u v) ws xs)
    (hp : ∀ a ∈ ws, ∀ b, Common u v a b → a = b ∨ ∀ j ∈ a, ∀ k ∈ a, π j = π k) :
    coordinate A P π f ws.flatten i = coordinate A P π f xs.flatten i := by
  induction hc generalizing P with
  | nil => rfl
  | @cons a b ws xs h _ ih =>
    have hab := h.perm hu
    have hx := one_parent A P π f i hab (hp a List.mem_cons_self b h)
    simp only [coordinate, List.flatten_cons, scan_append, cover_perm A hab] at hx ⊢
    rw [hx]
    exact congrArg (_ + ·) (ih _ (fun w hw => hp w (List.mem_cons_of_mem a hw)))

/-- The tile determines which part of the quotient owns a label. -/
def Separates (m : ℕ → ι → Bool) (u : List ι) (tile : ι → T) (L : ℕ) :=
  ∀ j ∈ u, ∀ k ∈ u, (∀ n < L, m n j = m n k) → tile j = tile k

theorem terminal {v : List ι} (hu : u.Perm v) {L : ℕ} (h : Separates m u π L) :
    coordinate A P π f (state m u L).flatten i =
      coordinate A P π f (state m v L).flatten i := by
  refine paired_price A P π f i hu (paired m u v L) ?_
  exact fun a ha _ _ => Or.inr fun _ hj _ hk =>
    h _ (mem m u ha hj) _ (mem m u ha hk) (agree m u ha hj hk)

variable [DecidableEq T] (tile : ι → T)

def Within (tile : ι → T) (u v : List ι) :=
  ∀ t, u.filter (fun i => tile i == t) = v.filter (fun i => tile i == t)

private theorem within_parent {u v a b : List ι} (hu : u.Perm v) (hw : Within tile u v)
    (hc : Common u v a b) (hp : ∀ j ∈ a, ∀ k ∈ a, tile j = tile k) : a = b := by
  have hab := hc.perm hu
  rcases a with _ | ⟨j,a⟩
  · exact List.Perm.nil_eq hab
  have h (k : ι) (hk : k ∈ j :: a) : (tile k == tile j) = true :=
    beq_iff_eq.mpr (hp k hk j List.mem_cons_self)
  have ha := List.filter_eq_self.mpr h
  have hb := List.filter_eq_self.mpr (fun k hk => h k (hab.mem_iff.mpr hk))
  rw [← ha, ← hb]
  obtain ⟨q, hq, rfl⟩ := hc
  rw [hq, List.filter_filter, List.filter_filter]
  simpa only [List.filter_filter, Bool.and_comm] using
    congrArg (List.filter q) (hw (tile j))

/-- When the input orders already agree inside each tile, the output
can use arbitrary label maps, in particular the actual endpoints. -/
theorem terminal_actual {v : List ι} (hu : u.Perm v) {L : ℕ}
    (h : Separates m u tile L) (hw : Within tile u v) :
    coordinate A P π f (state m u L).flatten i =
      coordinate A P π f (state m v L).flatten i := by
  refine paired_price A P π f i hu (paired m u v L) ?_
  exact fun a ha _ hc => Or.inl (within_parent tile hu hw hc fun _ hj _ hk =>
    h _ (mem m u ha hj) _ (mem m u ha hk) (agree m u ha hj hk))

end
end SFM.PriceTransport.Path
