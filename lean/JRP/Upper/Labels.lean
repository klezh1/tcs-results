module

public import JRP.Upper.Defs

/-!
The same relabelling works in both calendar reductions. Each label
identifies the child of the median path and one of its two endpoints.
False means left and true means right.
-/

@[expose] public section
namespace JRP.Upper
open Finset
open scoped Classical
noncomputable section

variable {ι : Type}

abbrev Key := ℕ × Bool

def label (h : ℕ) (m : ι → ℕ) (side : ι → Bool) (d : ℕ) (i : ι) : Key :=
  (idx h (d+1) (m i), side i)

def dest (h d : ℕ) (k : Key) : ℕ :=
  if k.2 then right h (d+1) k.1 else left h (d+1) k.1

def recover (h : ℕ) (m : ι → ℕ) (side : ι → Bool) (d : ℕ) (i : ι) : ℕ :=
  dest h d (label h m side d i)

def bunch (L : ι → Key) (S : Finset ι) (k : Key) : Finset ι :=
  S.filter fun i => L i = k

def grouped [Fintype ι] (h : ℕ) (g : Series ι) (m : ι → ℕ) (side : ι → Bool) : Series ι :=
  fun d S => ∑ k ∈ univ.image (label h m side d),
    g (dest h d k) (bunch (label h m side d) S k)

def goRight (h d t : ℕ) : Prop :=
  d < h ∧ idx h (d+1) t = 2 * idx h d t

def depthX (h K : ℕ) (x : Table ι) (m : ι → ℕ) : Table ι :=
  fun d => if d ≤ h then traced h K x m d else 0

def lightX (h K : ℕ) (x : Table ι) (m : ι → ℕ) : Table ι :=
  fun d => mask (fun i => ¬goRight h d (m i)) (depthX h K x m d)

def hardX (h K : ℕ) (x : Table ι) (m : ι → ℕ) : Table ι :=
  fun t i => ∑ d ∈ range (h+1),
    if goRight h d (m i) ∧ recover h m (fun _ => true) d i = t then traced h K x m d i else 0

end
end JRP.Upper
