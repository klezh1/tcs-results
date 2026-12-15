module

public import SFM.RepairLossCanon
public import SFM.CenterUpdateRetainer

/-!
# The deposited prefixes depend only on the common row

Even if the temporary ground changes, matching canonical data and
the same expanded addresses suffice.
-/

@[expose] public section
namespace SFM.Sparse.Canon.Same
open Finset BaseField Repair FiniteMenu.Catalogue
open scoped Classical
noncomputable section

variable {s : Budget.Scale} {Y Z : Type} [Fintype Y] [Fintype Z] {n N l l' : ℕ}
  {a b u h a' b' u' h' C : ℝ}
  {K : Canon s Y Z n N l a b u h C} {K' : Canon s Y Z n N l' a' b' u' h' C}
  {α ι α' ι' : Type} [DecidableEq α] [DecidableEq α']
  {hl : l = l'} (e : K.Same K' hl) (L : Port (Fin l) α ι) (L' : Port (Fin l') α' ι')
  (f : Finset α → Addr n) (f' : Finset α' → Addr n)

include e in
theorem deposit_eq
    (hp : ∀ U, f (L.side U) = f' (L'.side (U.map (finCongr hl).toEmbedding))) :
    K.deposit L f = K'.deposit L' f' := by
  have he := e.data
  obtain ⟨rfl,rfl,rfl,rfl,_⟩ := e
  subst l'
  rw [eq_of_heq he,deposit,deposit]
  refine Finset.image_congr fun U _ => ?_
  have hu : U.map (finCongr (rfl : l = l)).toEmbedding = U := by
    ext i
    simp
  exact (hp U).trans (congrArg (fun V => f' (L'.side V)) hu)

end
end SFM.Sparse.Canon.Same
