module

public import SFM.LiveProgressPersistence
public import SFM.LiveProgressTemplate

/-!
# Sparse fields with a common birth record

The clipped coordinates of a low support depend at birth only on the
support itself, its radius, the birth distances and the common mesh.
Holding these fixed gives equality of every offset at an unchanged
vertex. On the high supports the value is zero there regardless of
the current support.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset
open Finset CenterUpdate RestrictionAudit Sparse
open scoped Classical
noncomputable section

variable {n d : ℕ} {s : Budget.Scale}


variable {V Ω σ κ : Type} [Fintype V] [Fintype Ω] [Fintype κ] [DecidableEq V]
    (H H' : Current s V Ω σ κ) (f : κ)

theorem saved_congr {d' : ℕ} {a ε ζ : ℝ}
    (g : Grid s n (Fintype.card V) (H.G.factor f) a ε ζ d)
    (g' : Grid s n (Fintype.card V) (H'.G.factor f) a ε ζ d')
    (hr : H.G.factor f = H'.G.factor f)
    (he : H.G.factor f ≤ s.p (-960000) → H.G.outside f = H'.G.outside f)
    (hd : d = d')
    (hL : edge (old_distance H (H.G.factor f)) (original H) =
      edge (old_distance H' (H'.G.factor f)) (original H')) :
    saved H f g = saved H' f g' :=
  template_eq (H.G.available f) (H'.G.available f) g g'
    (edge_pseudo (old_pseudo H (H.G.factor_nonneg f)) (original H))
    (edge_pseudo (old_pseudo H' (H'.G.factor_nonneg f)) (original H'))
    hr he hd hL

end
end SFM.LiveProgress.Reset
