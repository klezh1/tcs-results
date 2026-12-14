module

public import JRP.Common

/-!
Rational price sketches for monotone submodular functions.
All statements are finite. The ground set need not be the entire type.
-/

@[expose] public section
namespace Sketch
open Finset
open scoped Classical
noncomputable section

variable {ι : Type}

structure Fee (ι : Type) where
  val : Finset ι → ℚ
  empty : val ∅ = 0
  mono : ∀ {A B : Finset ι}, A ⊆ B → val A ≤ val B
  submod : ∀ A B, val (A ∪ B) + val (A ∩ B) ≤ val A + val B

abbrev Vec (ι : Type) := ι → ℚ
abbrev Family (ι : Type) := Finset (Finset ι)

def price (a : Vec ι) (S : Finset ι) : ℚ := ∑ i ∈ S, a i

def Valid (f : Fee ι) (a : Vec ι) : Prop :=
  (∀ i, 0 ≤ a i) ∧ ∀ S, price a S ≤ f.val S

def Covers (f : Fee ι) (K T : ℚ) (C : Finset (Vec ι)) (S : Finset ι) : Prop :=
  f.val S ≤ 4 * K * T ∨ ∃ a ∈ C, T < price a S

structure Params where
  K : ℚ
  J : ℕ
  T : ℚ
  hK : 1 ≤ K
  hJ : 1 ≤ J
  hT : 0 < T

namespace Params

variable (p : Params)

theorem Kpos : 0 < p.K := lt_of_lt_of_le zero_lt_one p.hK
theorem Jpos : 0 < (p.J : ℚ) := by exact_mod_cast p.hJ

def step : ℚ := p.T / (p.K * p.J)
def mass : ℚ := p.K * p.T
def cap : ℚ := 3 * p.mass * 2 ^ p.J
def prob (u : ℚ) : ℚ := if u ≤ p.step then 1 else p.step / u
def boost (u : ℚ) : ℚ := max (p.prob u) (1 / p.K)
def ScaleOK (x d : ℚ) : Prop :=
  0 ≤ d ∧ ∃ j : ℕ, d ≤ 2 ^ j ∧ (j : ℚ) * p.T ≤ p.J * x

end Params
end
end Sketch
