module

public import JRP.Gap

/-!
The oracle lift uses many copies of each calendar request. A hidden
copy gets an independent uniform label from its own ticket dates.
In each feature, the public rule caps the number of participating
copies at qr. The hidden rule also caps each label at 4r.
-/

@[expose] public section

namespace JRP.Oracle
open Finset
open scoped Classical
noncomputable section

abbrev Job := Finset ℕ × ℕ
abbrev Placement := Job → ℕ
abbrev Fee := Finset Job → ℕ

/-- The extra factor funds the single-matroid variant even for a day
on which many features share one source row. -/
def copies (q r : ℕ) : ℕ := calT q * (q*r*((family q).card+1))
def jobs (q r : ℕ) : Finset Job := atoms (calT q) q ×ˢ range (copies q r)

def good (f : Fee) : Prop :=
  f ∅ = 0 ∧ (∀ A B, A ⊆ B → f A ≤ f B) ∧
    ∀ A B, f (A ∪ B) + f (A ∩ B) ≤ f A + f B

def eligible (q r : ℕ) (z : Placement) : Prop :=
  ∀ j ∈ jobs q r, (∃ x ∈ j.1, x ≤ z j) ∧ ∃ x ∈ j.1, z j ≤ x

def order (q r : ℕ) (z : Placement) (t : ℕ) : Finset Job :=
  (jobs q r).filter (fun j => z j = t)

def cost (q r : ℕ) (f : Fee) (z : Placement) : ℕ :=
  ∑ t ∈ Icc 1 (calT q), f (order q r z t)

def labels (J : Finset Job) : Finset Placement :=
  (J.pi (β := fun _ => ℕ) (fun j => j.1)).image
    (fun l j => if h : j ∈ J then l j h else 0)

def active (W : Finset ℕ) (S : Finset Job) : Finset Job :=
  S.filter (fun j => j.1 ⊆ W)

def bucket (S : Finset Job) (l : Placement) (t : ℕ) : Finset Job :=
  S.filter (fun j => l j = t)

def pubPart (q r : ℕ) (W : Finset ℕ) (S : Finset Job) : ℕ :=
  min (q*r) (active W S).card

def hidPart (q r : ℕ) (l : Placement) (W : Finset ℕ) (S : Finset Job) : ℕ :=
  min (q*r) (∑ t ∈ W, min (4*r) (bucket (active W S) l t).card)

def reference (q r : ℕ) (S : Finset Job) : ℕ :=
  ∑ i ∈ family q, pubPart q r (feature q i) S

def secret (q r : ℕ) (l : Placement) (S : Finset Job) : ℕ :=
  ∑ i ∈ family q, hidPart q r l (feature q i) S

def countBad (L : Finset Placement) (f : Fee) (g : Placement → Fee)
    (S : Finset Job) : ℕ :=
  ∑ l ∈ L, ind (f S ≠ g l S)

def ecost (q r : ℕ) : ℕ := r * (baseD q * q * (family q).card)

end
end JRP.Oracle
