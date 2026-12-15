module

public import SFM.FilterMeshPaid

/-!
# Turning measured cells into the actual family of primary probes

A family is any reindexing of active windows. The common threshold
and exponent come from the measured profile. On omitted windows the
positive charge is certified against the surviving slab, and a blank
window requires no certificate.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate RelativeGain BaseField BaseField.Windows
open Folds Widths FilterMesh
open scoped Classical
noncomputable section

variable {V Ω σ κ α β W : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  [LinearOrder β] {r : α ↪ β}
  (A : Frame P.layout r (scale P k) Ω)

def kept (x : Window V d) :=
  R.active_cell P A x ∧ ¬Current.Active.omitted (H := H) (FilterMesh.width x.1) x.2

theorem skipped {x : Window V d} (hx : ¬R.kept P A x)
    (o : Ω) (ho : o ∈ A.ν.support)
    (hp : 0 < piece P.layout.q (FilterMesh.grids (Fintype.card V) d)
      (Sparse.oracle A o) (pull R.bank (plateau d) (lift P)) x) :
    Short P.layout (fun z => H.center z) (s.p (-32000000)) (2*s.p (-32000000))
      (points d) x.2 (FilterMesh.width x.1) :=
  R.mesh_short P _ x hp (not_not.mp fun hn => hx ⟨⟨o,ho,hp⟩,hn⟩)

variable (w : W → Window V d) (Z : ∀ a, R.offerAt P A (w a))

def field : Primary.Field P.Index W where
  angle a := pull R.bank (plateau d) (lift P) (w a).1
  threshold a := (Z a).y
  depth a := (Z a).depth

theorem field_exponent (a : W) :
    2 ^ (R.field P A w Z).depth a ≤ n^2 :=
  (Z a).depth_bound.trans (ticks_le R.size R.tick)

theorem field_paid {ρ : RestrictionAudit.Labels (Fin n) α} {l : List (Finset (Fin n))}
    (hp : R.primary_paid P ρ l) :
    (R.field P A w Z).MasksPaid P.layout.q (Masks.project ρ P.layout.A) l :=
  (R.field P A w Z).paid_of_primary P.layout.q (fun a => hp (w a).1)

theorem field_chosen (a : W) (o : Ω) (ho : o ∈ A.ν.support) :
    let F := R.field P A w Z
    Chosen (points d) P.layout.q (F.angle a) (w a).2 (FilterMesh.width (w a).1)
      (F.windows A |>.prob a) (F.windows A |>.mass a o) (Sparse.oracle A o) :=
  (Z a).chosen o ho

theorem field_mass (a : W) (o : Ω) (ho : o ∈ A.ν.support) :
    0 < ((R.field P A w Z).windows A).mass a o :=
  (Z a).real_price o ho

theorem field_sides (a : W) :
    let F := R.field P A w Z
    (F.left P.layout.q a).Nonempty ∧ (F.right P.layout.q a).Nonempty := by
  obtain ⟨o,ho⟩ := RelativeGain.Rows.nonempty A.ν
  exact profile_pair ((Z a).real_price o ho)

theorem field_inside (a : W) {i : P.Index}
    (hi : i ∈ (R.field P A w Z).left P.layout.q a ∨ i ∈ (R.field P A w Z).right P.layout.q a) :
    inside (FilterMesh.width (w a).1) (w a).2 (P.layout.q i) := by
  have hb := pull_bound R.bank (lift P) (plateau_pos d).le (plateau_lt d)
    (Repair.Dyadic.unit_pos d) (w a).1 i
  exact hi.elim (in_plus hb (Z a).lower (Z a).upper) (in_minus hb (Z a).lower (Z a).upper)

theorem field_pair (a : W) {i j : P.Index}
    (hi : i ∈ (R.field P A w Z).left P.layout.q a)
    (hj : j ∈ (R.field P A w Z).right P.layout.q a) :
    |P.layout.q i - P.layout.q j| ≤ FilterMesh.width (w a).1 / 2 ∧
    FilterMesh.width (w a).1 ≤ (4 * s.p 64 / plateau d) * H.G.base (P.mark i) (P.mark j) := by
  refine pull_pair R.bank (lift P) P.layout.q (plateau_pos _) (plateau_lt _)
    (Repair.Dyadic.unit_pos d) (plateau_cost _) (s.pzero.ge.trans (s.mono (by decide)))
    (w a).1 ?_ hi hj
  exact Reset.tick_lower (H := H) R.tick (P.mark i) (P.mark j)

end
end SFM.LiveProgress.Reset.Design
