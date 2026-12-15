module

public import SFM.BaseFieldInvoice
public import SFM.BaseFieldChunks
public import SFM.Interleave
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Exact prices by constant runs

The measured order loss can use two endpoint queries per run. Each
position appears at most once before sorting, and at most once in
each stable key group after sorting.
-/

@[expose] public section
namespace SFM.BaseField
open Finset Interleave Runs
noncomputable section

namespace Invoice
variable {α : Type} {m n d N : ℕ} (I : Invoice α m d N) (J : Invoice α n d N)

def join : Invoice α (m+n) d N where
  a := Fin.append I.a J.a
  b := Fin.append I.b J.b
  weight := Fin.append I.weight J.weight
  bounded i := by
    cases i using Fin.addCases with
    | left j => simpa using I.bounded j
    | right j => simpa using J.bounded j

theorem join_value (f : Finset α → ℝ) :
    (I.join J).value f = I.value f + J.value f := by
  simp only [value,Fin.sum_univ_add,join,Fin.append_left,Fin.append_right]

def flip : Invoice α m d N :=
  ⟨I.b,I.a,I.weight,I.bounded⟩

theorem flip_value (f : Finset α → ℝ) : I.flip.value f = -I.value f := by
  unfold value flip
  rw [← sum_neg_distrib]
  exact sum_congr rfl (fun i _ => by dsimp; ring)

def zero (α : Type) (m d N : ℕ) : Invoice α m d N :=
  ⟨fun _ => ∅,fun _ => ∅,fun _ => 0,fun _ => by simp⟩

theorem zero_value (f : Finset α → ℝ) : (zero α m d N).value f = 0 := by
  simp [value,zero]

end Invoice

namespace Runs

variable {α ι K : Type} [DecidableEq α] [LinearOrder K] {m n d N : ℕ}
  {P : Finset α} {A : ι → Finset α} {v : ι → ℝ} {l l' : List ι}

def Priced (A : ι → Finset α) (P : Finset α) (v : ι → ℝ) (l : List ι) (m d N : ℕ) :=
  ∃ I : Invoice α m d N, ∀ f, I.value f = scan A (price A f v) P l

def Small (d N : ℕ) (v : ι → ℝ) (l : List ι) :=
  ∀ i ∈ l, ∃ z : ℤ, |z| ≤ (N:ℤ) ∧ v i = (z:ℝ) / (2:ℝ)^d

theorem Priced.empty : Priced A P v [] m d N :=
  ⟨Invoice.zero _ _ _ _,fun f => Invoice.zero_value f⟩

theorem Priced.pad (h : Priced A P v l m d N) (hle : m ≤ n) : Priced A P v l n d N := by
  obtain ⟨I,he⟩ := h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hle
  exact ⟨I.join (Invoice.zero _ j _ _),fun f => by
    rw [Invoice.join_value,Invoice.zero_value,add_zero,he]⟩

theorem Priced.append (h : Priced A P v l m d N)
    (k : Priced A (P ∪ cover A l) v l' n d N) : Priced A P v (l ++ l') (m+n) d N := by
  obtain ⟨I,he⟩ := h
  obtain ⟨J,hj⟩ := k
  exact ⟨I.join J,fun f => by rw [Invoice.join_value,he,hj,scan_append]⟩

theorem uniform (f : Finset α → ℝ) (P : Finset α) (A : ι → Finset α) {x : ℝ}
    (hv : ∀ i ∈ l, v i = x) :
    scan A (price A f v) P l = x * (f (P ∪ cover A l) - f P) := by
  induction l generalizing P with
  | nil => simp [scan,cover]
  | cons i l ih =>
    rw [scan,price,hv i List.mem_cons_self,ih _ (fun j hj => hv _ (List.mem_cons_of_mem _ hj)),
      cover,← union_assoc]
    ring

theorem Priced.run (hc : constant v l) (hv : Small d N v l) :
    Priced A P v l 1 d N := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hc.1
  obtain ⟨z,hz,he⟩ := hv x hx
  refine ⟨⟨fun _ => P ∪ cover A l,fun _ => P,fun _ => z,fun _ => hz⟩,fun f => ?_⟩
  rw [uniform f P A (fun i hi => (hc.2 i hi x hx).trans he)]
  simp [Invoice.value]

theorem Priced.parts {r : List (List ι)} (hc : ∀ u ∈ r, constant v u)
    (hv : Small d N v r.flatten) : Priced A P v r.flatten r.length d N := by
  induction r generalizing P with
  | nil => exact .empty
  | cons l r ih =>
    rw [List.flatten_cons,List.length_cons,Nat.add_comm]
    rw [List.flatten_cons] at hv
    exact (Priced.run (hc _ List.mem_cons_self)
      (fun i hi => hv i (List.mem_append_left _ hi))).append
        (ih (fun u hu => hc u (List.mem_cons_of_mem _ hu))
          (fun i hi => hv i (List.mem_append_right _ hi)))

theorem Priced.sorted (ho : l.Pairwise fun i j => v j ≤ v i) (hv : Small d N v l) :
    Priced A P v l (occupied v l).card d N := by
  obtain ⟨r,hr,hn,hc⟩ := chunks v ho
  rw [← hn,← hr]
  exact .parts hc (by rwa [hr])

theorem Priced.groups (key : ι → K) (ks : List K) (ho : l.Pairwise fun i j => v j ≤ v i)
    (hv : Small d N v l) :
    Priced A P v (order key ks l) ((occupied v l).card * ks.length) d N := by
  induction ks generalizing P with
  | nil => exact .empty
  | cons k ks ih =>
    have hx : occupied v (group key k l) ⊆ occupied v l := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := (mem_occupied _).mp hx
      exact (mem_occupied _).mpr ⟨i,(mem_group.mp hi).1,rfl⟩
    have he : (group key k l).Pairwise (fun i j => v j ≤ v i) := ho.filter _
    rw [order_cons,List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact ((Priced.sorted he (fun i hi => hv i (mem_group.mp hi).1)).pad (card_le_card hx)).append ih

end Runs
end
end SFM.BaseField
