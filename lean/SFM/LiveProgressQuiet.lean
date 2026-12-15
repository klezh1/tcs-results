module

public import SFM.LiveProgressSaved
public import SFM.LiveProgressSame

/-!
# The sparse choice under an unchanged current metric

The predicate selecting a published sheet depends only on the
current weighted distance, the unmarked set, and the stored template.
Proof terms, and in particular the worlds giving rise to the metric,
do not affect this choice.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset
open Finset Sparse CenterUpdate
open scoped Classical
noncomputable section

variable {V Ω σ κ : Type} [Fintype V] [Fintype Ω] [Fintype κ] [DecidableEq V]
  {n d d' : ℕ} {s : Budget.Scale} {r r' a ε ζ b b' : ℝ}
  {E E' Z Z' : Finset V} {l l' : V → V → ℝ}
  {v v' : FieldIndex n (Fintype.card V) → V → ℝ}

omit [DecidableEq V] in
theorem same_choice {h : E.Nonempty} {h' : E'.Nonempty}
    (A : ∃ y : Sparse.Data V n, Series s E h l r a ε ζ b d y ∧
      ∀ t i, i ∉ Z → entry r a ε ζ d y t i = v t i)
    (B : ∃ y : Sparse.Data V n, Series s E' h' l' r' a ε ζ b' d' y ∧
      ∀ t i, i ∉ Z' → entry r' a ε ζ d' y t i = v' t i)
    (hr : r = r') (he : E = E') (hl : l = l') (hb : b = b')
    (hd : d = d') (hz : Z = Z') (hv : v = v') : A.choose = B.choose := by
  subst r' E' l' b' d' Z' v'
  rfl

variable [Fintype σ] (H H' : Current s V Ω σ κ) (f : κ)

theorem unchanged_data (g : Grid s n (Fintype.card V) (H.G.factor f) a ε ζ d)
    (g' : Grid s n (Fintype.card V) (H'.G.factor f) a ε ζ d')
    (hr : H.G.factor f = H'.G.factor f)
    (he : H.G.outside f = H'.G.outside f)
    (hl : edge (H.G.scaled f) H.q = edge (H'.G.scaled f) H'.q)
    (hd : d = d') (hz : exposed H = exposed H')
    (hL : edge (old_distance H (H.G.factor f)) (original H) =
      edge (old_distance H' (H'.G.factor f)) (original H')) :
    (prepare H f g).choose = (prepare H' f g').choose :=
  same_choice (prepare H f g) (prepare H' f g') hr he hl
    (by simp only [perturb,hr]) hd hz (saved_congr H H' f g g' hr (fun _ => he) hd hL)

end
end SFM.LiveProgress.Reset
