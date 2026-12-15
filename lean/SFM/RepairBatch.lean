module

public import SFM.Repair
public import SFM.Kernels

/-!
# Pay only for the missing addresses

This file uses the observation rule of the query theorem. A batch can
make queries in fixed order, then branch on the supported signs revealed
by its final query. An empty batch passes along the previous reply.
The signal budget does not change.
-/

@[expose] public section
namespace SFM.Repair

open Finset Kernels
open scoped Classical
noncomputable section

variable {Q R Y Ω A Code : Type} {S : List Q → Type}

def post : List Q → List Q → List Q
  | [], h => h
  | q :: l, h => post l (q :: h)

theorem mem_post {q : Q} (l h : List Q) : q ∈ post l h ↔ q ∈ l ∨ q ∈ h := by
  induction l generalizing h with
  | nil => simp [post]
  | cons p l ih =>
    rw [post, ih, List.mem_cons, List.mem_cons]
    tauto

theorem post_length (l h : List Q) : (post l h).length = l.length + h.length := by
  induction l generalizing h with
  | nil => simp [post]
  | cons p l ih => rw [post, ih, List.length_cons, List.length_cons]; omega

def buy {d H : ℕ} :
    (l h : List Q) → R → (R → Policy Q R Y S (post l h) d H) →
      Policy Q R Y S h (d + l.length) H
  | [], _, r, k => k r
  | q :: l, h, _, k => .query q (fun r => buy l (q :: h) r k)

def lastReply (P : Problem Ω Code Q A R Y S) (x : Ω) (h : List Q) :=
  P.read h (P.obs (P.tag x) h)

theorem chance_buy {d H : ℕ} (P : Problem Ω Code Q A R Y S) (x : Ω)
    (l h : List Q) (k : R → Policy Q R Y S (post l h) d H) :
    chance P P.prob x (buy l h (lastReply P x h) k) =
      chance P P.prob x (k (lastReply P x (post l h))) := by
  induction l generalizing h with
  | nil => rfl
  | cons q l ih =>
    rw [buy, chance]
    exact ih (q :: h) k

variable [DecidableEq Q]

/-- No address is requested twice, even when several records share it. -/
def fresh (h : List Q) (req : Finset Q) := (req \ h.toFinset).toList

def extend (h : List Q) (req : Finset Q) : List Q := post (fresh h req) h

theorem fresh_length (h : List Q) (req : Finset Q) :
    (fresh h req).length = (req \ h.toFinset).card := by
  simp [fresh]

theorem fresh_nodup (h : List Q) (req : Finset Q) : (fresh h req).Nodup :=
  nodup_toList _

theorem mem_fresh {q : Q} {h : List Q} {req : Finset Q} :
    q ∈ fresh h req ↔ q ∈ req ∧ q ∉ h := by
  simp [fresh]

theorem mem_extend {q : Q} {h : List Q} {req : Finset Q} :
    q ∈ extend h req ↔ q ∈ req ∨ q ∈ h := by
  rw [extend, mem_post, mem_fresh]
  tauto

theorem fresh_bound {h : List Q} {old new : Finset Q}
    (hpaid : old ⊆ h.toFinset) :
    (fresh h new).length ≤ (new \ old).card := by
  rw [fresh_length]
  refine card_le_card fun q hq => ?_
  obtain ⟨hm, hn⟩ := mem_sdiff.mp hq
  exact mem_sdiff.mpr ⟨hm, fun ho => hn (hpaid ho)⟩

theorem extend_contains (h : List Q) (req : Finset Q) :
    req ⊆ (extend h req).toFinset :=
  fun _ hq => List.mem_toFinset.mpr (mem_extend.mpr (Or.inl hq))

theorem supported_of_extend (h : List Q) {req : Finset Q} {a : Form Q}
    (ha : ∀ q ∉ req, a.coeff q = 0) : a.Supported (extend h req) :=
  fun q hq => ha q (fun hu => hq (mem_extend.mpr (Or.inl hu)))

theorem ratio_of_extend (h : List Q) {req : Finset Q} {r : Ratio Q}
    (ha : ∀ q ∉ req, r.num.coeff q = 0 ∧ r.den.coeff q = 0) :
    r.Supported (extend h req) :=
  ⟨supported_of_extend h (fun q hq => (ha q hq).1),
    supported_of_extend h (fun q hq => (ha q hq).2)⟩

theorem signs_of_extend {I J : Type} [Fintype Q] (M : Menu Q I J)
    (f : Q → ℝ) (h : List Q) {req : Finset Q} {i : I}
    (ha : ∀ q ∉ req, (M.form i).coeff q = 0) :
    M.restrictSigns (extend h req) (M.signs f) i = M.signs f i :=
  ite_eq_left (supported_of_extend h ha)

/-- All continuations run on the genuine enlarged history, irrespective
of the number of earlier occurrences of a cached address. -/
theorem batch {d H : ℕ} (P : Problem Ω Code Q A R Y S) (h : List Q) (req : Finset Q)
    (k : R → Policy Q R Y S (extend h req) d H) :
    ∃ p : R → Policy Q R Y S h (d + (fresh h req).length) H,
      ∀ x : Ω, chance P P.prob x (p (lastReply P x h)) =
        chance P P.prob x (k (lastReply P x (extend h req))) :=
  ⟨fun r => buy (fresh h req) h r k, fun x => chance_buy P x _ _ k⟩

/-- Arbitrarily many labels can share a key. This bound charges local
records only at keys where the public input to the record changed. -/
theorem changed_addresses {ι A : Type*} [DecidableEq ι] (nodes : Finset ι) (x y : ι → A)
    (read : ι → A → Finset Q) (dirty : Finset ι)
    (hstable : ∀ i ∈ nodes, i ∉ dirty → x i = y i)
    (h : List Q) (hpaid : (nodes.biUnion fun i => read i (x i)) ⊆ h.toFinset) :
    (fresh h (nodes.biUnion fun i => read i (y i))).length ≤
      ∑ i ∈ nodes ∩ dirty, (read i (y i)).card := by
  refine (fresh_bound hpaid).trans ?_
  refine le_trans ?_ (card_biUnion_le (s := nodes ∩ dirty) (t := fun i => read i (y i)))
  apply card_le_card
  intro q hq
  obtain ⟨hm, hn⟩ := mem_sdiff.mp hq
  obtain ⟨i, hi, hr⟩ := mem_biUnion.mp hm
  by_cases hd : i ∈ dirty
  · exact mem_biUnion.mpr ⟨i, mem_inter.mpr ⟨hi, hd⟩, hr⟩
  exact False.elim (hn (mem_biUnion.mpr ⟨i, hi, by rw [hstable i hi hd]; exact hr⟩))

end
end SFM.Repair
