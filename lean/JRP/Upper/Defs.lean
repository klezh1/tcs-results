module

public import JRP.Common

/-!
Definitions for the rounding theorem. Times are zero based in this part.
Amounts are integers in units of a common denominator K. Prices are
integer valued as well, since rational prices can be scaled uniformly.
-/

@[expose] public section
namespace JRP.Upper
open Finset
open scoped Classical
noncomputable section

abbrev Vec (ι : Type) := ι → ℕ
abbrev Table (ι : Type) := ℕ → Vec ι
abbrev Rate (ι : Type) := Finset ι → ℕ
abbrev Series (ι : Type) := ℕ → Rate ι

variable {ι : Type}

def scale (k : ℕ) (u : Vec ι) : Vec ι := fun i => k * u i
def cap (K : ℕ) (u : Vec ι) : Vec ι := fun i => min K (u i)
def excess (K : ℕ) (u : Vec ι) : Vec ι := fun i => u i - K
def mask (P : ι → Prop) (u : Vec ι) : Vec ι := fun i => if P i then u i else 0
def mass (x : Table ι) (J : Finset ℕ) : Vec ι := fun i => ∑ t ∈ J, x t i
def total (T : ℕ) (x : Table ι) (i : ι) := mass x (range T) i
def times (k : ℕ) (x : Table ι) : Table ι := fun t => scale k (x t)
def crew (A : Finset ι) (z : ι → ℕ) (t : ℕ) : Finset ι := A.filter (fun i => z i = t)
def paid (T : ℕ) (g : Series ι) (A : Finset ι) (z : ι → ℕ) : ℕ :=
  ∑ t ∈ range T, g t (crew A z t)

variable [DecidableEq ι]

structure OK (g : Rate ι) : Prop where
  nil : g ∅ = 0
  mono : ∀ ⦃S T⦄, S ⊆ T → g S ≤ g T
  sub : ∀ S T, g (S ∪ T) + g (S ∩ T) ≤ g S + g T

structure Chrono (g : Series ι) : Prop where
  ok : ∀ t, OK (g t)
  inc : ∀ ⦃s t : ℕ⦄, s ≤ t → ∀ ⦃A B : Finset ι⦄, A ⊆ B →
          g s B + g t A ≤ g s A + g t B

variable [Fintype ι]

def layer (u : Vec ι) (j : ℕ) : Finset ι := univ.filter (fun i => j < u i)
def height (u : Vec ι) : ℕ := univ.sup u
def lov (g : Rate ι) (u : Vec ι) : ℕ := ∑ j ∈ range (height u), g (layer u j)
def frac (T : ℕ) (g : Series ι) (x : Table ι) : ℕ :=
  ∑ t ∈ range T, lov (g t) (x t)

section Cells

def width (h d : ℕ) : ℕ := 2^(h-d)
def left (h d c : ℕ) : ℕ := c * width h d
def right (h d c : ℕ) : ℕ := (c+1) * width h d - 1
def cell (h d c : ℕ) : Finset ℕ := Ico (left h d c) ((c+1) * width h d)
def idx (h d t : ℕ) : ℕ := t / width h d
def cut (h d c : ℕ) : ℕ := left h (d+1) (2*c+1)
def site (h d c : ℕ) : ℕ := if d < h then cut h d c else c

def node (h K : ℕ) (x : Table ι) (d c : ℕ) : Vec ι :=
  cap K (mass x (cell h d c))
def emit (h K : ℕ) (x : Table ι) (d c : ℕ) : Vec ι :=
  if d < h then excess K (node h K x (d+1) (2*c) + node h K x (d+1) (2*c+1))
  else excess K (x c)

def traced (h K : ℕ) (x : Table ι) (m : ι → ℕ) : Table ι :=
  fun d i => emit h K (times 2 x) d (idx h d (m i)) i

def OnPath (h K : ℕ) (x : Table ι) (m : ι → ℕ) (i : ι) : Prop :=
  m i < 2^h ∧ 0 < x (m i) i ∧ ∀ d c, d ≤ h → c < 2^d →
    0 < emit h K (times 2 x) d c i → idx h d (m i) = c

def Anc (h b t : ℕ) : Prop :=
  ∃ e ≤ h, t + 1 = (b / 2^e + 1) * 2^e
end Cells

end
end JRP.Upper
