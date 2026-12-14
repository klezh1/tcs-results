module

public import JRP.Upper.Anc

/-!
Residuals, block interiors and boundaries used for ancestor menus.
The residual operators discard up to K units per row from the left
and right ends respectively. A boundary may also be used directly.
-/

@[expose] public section
namespace JRP.Upper
open Finset
noncomputable section

variable {ι : Type}

def prefixRes (K : ℕ) (x : Table ι) : Table ι :=
  fun t => excess K (cap K (mass x (range t)) + x t)

def suffixRes (T K : ℕ) (x : Table ι) : Table ι :=
  fun t => excess K (x t + cap K (mass x (Ico (t+1) T)))

def inside (s : ℕ) (x : Table ι) (j : ℕ) : Table ι :=
  fun t => if t+1 < 2^s then x (j*2^s+t) else 0

def border (s : ℕ) (x : Table ι) : Table ι := fun j => x (bd s j)

def direct (u s K : ℕ) (x : Table ι) : Table ι :=
  fun j => excess K (cap K (mass (inside s x j) (range (2^s))) +
    cap K (mass (border s x) (Ico j (2^u))))

def localG (s : ℕ) (g : Series ι) (j : ℕ) : Series ι := fun t => g (j*2^s+t)
def edgeG (s : ℕ) (g : Series ι) : Series ι := fun j => g (bd s j)

end
end JRP.Upper
