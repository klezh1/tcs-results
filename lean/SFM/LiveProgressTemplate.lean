module

public import SFM.LiveProgressSeries
public import SFM.LiveProgressAngles

/-!
# Dependence of the stored scalar on the birth geometry
-/

@[expose] public section
namespace SFM.LiveProgress.Reset
open Finset Sparse
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {n d d' : ℕ} {s : Budget.Scale}
  {r r' a ε ζ : ℝ} {E E' : Finset V} {l l' : V → V → ℝ}

def template (h : E.Nonempty) (g : Grid s n (Fintype.card V) r a ε ζ d)
    (hl : Layers.IsPseudometric l) (t : FieldIndex n (Fintype.card V)) (i : V) :=
  if r ≤ s.p (-960000) then
    entry r a ε ζ d
      (fun j y z => max 0 ((Series.prepare h g hl).choose j y z - allowance s)) t i
  else 0

theorem template_eq (h : E.Nonempty) (h' : E'.Nonempty)
    (g : Grid s n (Fintype.card V) r a ε ζ d)
    (g' : Grid s n (Fintype.card V) r' a ε ζ d')
    (hl : Layers.IsPseudometric l) (hl' : Layers.IsPseudometric l')
    (hr : r = r') (he : r ≤ s.p (-960000) → E = E')
    (hd : d = d') (hi : l = l') :
    template h g hl = template h' g' hl' := by
  subst r' d' l'
  by_cases hu : r ≤ s.p (-960000)
  · specialize he hu
    subst E'
    rfl
  · funext t i
    rw [template,template,ite_eq_right hu,ite_eq_right hu]

omit [DecidableEq V] in
theorem same_angle {x y : Sparse.Data V n} {b b' : ℝ}
    (h : E.Nonempty) (h' : E'.Nonempty)
    (A : Series s E h l r a ε ζ b d x) (B : Series s E' h' l' r' a ε ζ b' d' y)
    (t : FieldIndex n (Fintype.card V)) {i j : V}
    (hr : r = r') (hd : d = d')
    (he : entry r a ε ζ d x t i = entry r' a ε ζ d' y t j)
    (k : ℕ) (hk : k < count a (BaseField.span ζ d) r t.1) :
    phase ε ζ (d+t.1) (prefield a x t) k i = phase ε ζ (d'+t.1) (prefield a y t) k j := by
  subst r' d'
  exact active_phase A B t he k hk

end
end SFM.LiveProgress.Reset
