module

public import JRP.Selector

/-!
The preorder embedding, using integer prefixes in radix a+1. All digits
on a path are nonzero. A zero suffix names the corresponding ancestor.
-/

@[expose] public section

namespace JRP
open Finset
open scoped Classical
noncomputable section

def paths (D a : ℕ) : Finset Seq := box (D+1) (fun _ => a)
def horizon (D a : ℕ) : ℕ := (a+1)^(D+1)
def pt (D a : ℕ) (x : Seq) (i : ℕ) : ℕ :=
  ∑ t ∈ Ico i (D+1), (x t + 1) * (a+1)^t

def child (x : Seq) (r c : ℕ) : Seq := Function.update x (r-1) c
def sector (D a : ℕ) (x : Seq) (r c : ℕ) : Finset ℕ :=
  Ico (pt D a x r + (c+1) * (a+1)^(r-1)) (pt D a x r + (c+2) * (a+1)^(r-1))

def project (D a : ℕ) (x : Seq) (z : ℕ) : ℕ :=
  1 + ((Icc 1 D).filter (fun i => z < pt D a x i)).card

def along (D a : ℕ) (x : Seq) (F : Rule) : Rule :=
  fun X => project D a x (F (X.image (pt D a x)))

def test (D a : ℕ) (x : Seq) (Y : Finset ℕ) (r : ℕ) : Finset ℕ :=
  ((Icc r D).image (pt D a x)) ∪
    (range a).biUnion (fun c => Y.image (pt D a (child x r c)))

def bill (q : ℕ) (F : Rule) (W : Finset ℕ) : Finset ℕ :=
  (W.powersetCard q).image F

def blockY (m B : ℕ) (t : Seq × Seq) : Finset ℕ :=
  pref (marks m B t.1 t.2) m

def sample (m B a : ℕ) (x : Seq) (t : Seq × Seq) : Finset ℕ :=
  test (dom m B) a x (blockY m B t) (terminal m B t.2)

def samples (m B a : ℕ) : Finset (Seq × (Seq × Seq)) :=
  paths (dom m B) a ×ˢ trials m B

end
end JRP
