module

public import SFM.BaseFieldKeys

/-!
# A serial schedule for every stable merge

Move each right-hand run across the still-unmerged left-hand suffix,
starting at the largest key. Every actual move is a strict inversion of
two nonempty whole runs. The schedule uses at most the square of the
number of possible keys and keeps both orders within equal keys.
-/

@[expose] public section
namespace SFM.BaseField.Runs

variable {ι κ : Type*} [LinearOrder κ]

/-- The budget bounds the number of whole-run swaps. -/
inductive Schedule (key : ι → κ) (q : ι → ℝ) : ℕ → List ι → List ι → Prop
  | idle (m : ℕ) (u : List ι) : Schedule key q m u u
  | move (pre post : List ι) {L R : List ι} {i j : ι}
      (hi : i ∈ L) (hj : j ∈ R)
      (hl : ∀ x ∈ L, key x = key i) (hr : ∀ y ∈ R, key y = key j)
      (ho : ∀ x ∈ L, ∀ y ∈ R, q y ≤ q x) (hk : key i < key j) :
      Schedule key q 1 (pre ++ (L ++ R) ++ post) (pre ++ (R ++ L) ++ post)
  | join {m n : ℕ} {u v w : List ι}
      (left : Schedule key q m u v) (right : Schedule key q n v w) :
      Schedule key q (m+n) u w

variable {m n : ℕ} {key : ι → κ} {q : ι → ℝ} {u v : List ι}

namespace Schedule

theorem perm (h : Schedule key q m u v) : u.Perm v := by
  induction h with
  | idle => exact .refl _
  | move pre post => exact Slots.swap_perm pre post _ _
  | join _ _ hl hr => exact hl.trans hr

theorem pad (h : Schedule key q m u v) (hn : m ≤ n) : Schedule key q n u v := by
  have hh := h.join (.idle (n-m) v)
  rwa [Nat.add_sub_of_le hn] at hh

theorem extend (h : Schedule key q m u v) (p s : List ι) :
    Schedule key q m (p ++ u ++ s) (p ++ v ++ s) := by
  induction h with
  | idle => exact .idle _ _
  | move pre post hi hj hl hr ho hk =>
    simpa only [List.append_assoc] using
      Schedule.move (p ++ pre) (post ++ s) hi hj hl hr ho hk
  | join _ _ hl hr => exact hl.join hr

theorem adjacent {x y : κ}
    (hl : ∀ i ∈ u, key i = x) (hr : ∀ j ∈ v, key j = y)
    (ho : ∀ i ∈ u, ∀ j ∈ v, q j ≤ q i) (hxy : x < y) :
    Schedule key q 1 (u ++ v) (v ++ u) := by
  by_cases hu : u = []
  · simp only [hu,List.nil_append,List.append_nil]
    exact .idle _ _
  by_cases hv : v = []
  · simp only [hv,List.nil_append,List.append_nil]
    exact .idle _ _
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ hu
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil _ hv
  have hl' := fun a ha => (hl a ha).trans (hl i hi).symm
  have hr' := fun b hb => (hr b hb).trans (hr j hj).symm
  have hk : key i < key j := by rw [hl i hi,hr j hj]; exact hxy
  simpa only [List.nil_append,List.append_nil] using Schedule.move [] [] hi hj hl' hr' ho hk

theorem slide (key : ι → κ) {ks : List κ} {k : κ}
    (hg : ∀ a ∈ ks, a < k) (ho : ∀ i ∈ u, ∀ j ∈ v, q j ≤ q i) :
    Schedule key q ks.length (order key ks u ++ group key k v)
      (group key k v ++ order key ks u) := by
  induction ks with
  | nil =>
    simp only [order,List.flatMap_nil,List.nil_append,List.append_nil]
    exact .idle _ _
  | cons a ks ih =>
    have h₁ := ih (fun b hb => hg b (List.mem_cons_of_mem _ hb))
    have h₂ : Schedule key q 1 (group key a u ++ group key k v)
        (group key k v ++ group key a u) :=
      adjacent (fun _ hi => (mem_group.mp hi).2) (fun _ hj => (mem_group.mp hj).2)
        (fun i hi j hj => ho i (mem_group.mp hi).1 j (mem_group.mp hj).1)
        (hg a List.mem_cons_self)
    have h₁' := h₁.extend (group key a u) []
    have h₂' := h₂.extend [] (order key ks u)
    simp only [List.append_nil,List.nil_append,List.append_assoc] at h₁' h₂'
    simpa only [List.length_cons,order_cons,List.append_assoc] using h₁'.join h₂'

/-- Every possible key, including those with empty runs, is taken from
one public list. The same list is valid for both children. -/
theorem merge (key : ι → κ) {ks : List κ}
    (hs : ks.Pairwise (· > ·)) (ho : ∀ i ∈ u, ∀ j ∈ v, q j ≤ q i) :
    Schedule key q (ks.length ^ 2) (order key ks u ++ order key ks v)
      (order key ks (u ++ v)) := by
  induction ks with
  | nil => exact .idle _ _
  | cons a ks ih =>
    obtain ⟨ha,hs'⟩ := List.pairwise_cons.mp hs
    have h₁ := (slide key ha ho).extend (group key a u) (order key ks v)
    have h₂ := (ih hs').extend (group key a u ++ group key a v) []
    simp only [List.append_nil,List.append_assoc] at h₁ h₂
    have hc : ks.length + ks.length ^ 2 ≤ (a :: ks).length ^ 2 := by
      rw [List.length_cons,add_sq]
      omega
    simpa only [order_cons,group_append,List.append_assoc] using (h₁.join h₂).pad hc

end Schedule
end SFM.BaseField.Runs
