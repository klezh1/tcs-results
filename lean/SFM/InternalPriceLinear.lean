module

public import SFM.InternalPriceLinearWindows
public import SFM.InternalPriceScaled

/-!
# Settings from local changes at fixed prefixes

Each window carries a permutation and a ledger of charged atoms. The
only identity asked of a ledger is local, for the same prefix for
every activation pattern. Actual lifted prices and the global signed
representation are constructed from these data.
-/

@[expose] public section
namespace SFM.InternalPrice
open Finset Slab SlabSlack LiveProgress BaseField Interleave
open scoped Classical
noncomputable section

variable {α ι σ β Ω K W : Type*}
  [Fintype α] [Fintype ι] [Fintype σ] [DecidableEq α] [DecidableEq ι]
  [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β} {q : Scale ι}
  [Fintype K] [Fintype W] [DecidableEq W]
  (A : Frame D r q Ω) (s : Budget.Scale)

structure LinearPlan (K W : Type*) [Fintype K] [Fintype W] [DecidableEq W] where
  ls : List W
  nodup : ls.Nodup
  full : ls.toFinset = univ
  p : W → ℝ
  valid : ∀ w, 0 ≤ p w ∧ p w ≤ 1
  old : Ω → W → List ι
  new : Ω → W → List ι
  path : Ω → W → List K
  sites : Ω → K → Site α
  origin : ∀ o, ls.flatMap (old o) = D.order
  permute : ∀ o w, (new o w).Perm (old o w)
  changes : ∀ o w x, Pieces.localChange D.A (old o) (new o) r (A.V o).f x
    (sites o) (path o) w (Pieces.start D.A (old o) ls w)
  dist : Ω → K → ℝ
  d : Ω → ℝ
  floor : ∀ o, s.p (-32000321) ≤ d o
  length : ∀ o k, d o ≤ dist o k
  L : Ω → W → ℝ
  cost : ∀ o w, routeCost (sites o) (A.V o).f (dist o) (path o w) ≤ L o w

namespace LinearPlan

variable {A s} (P : LinearPlan A s K W)

def order (o : Ω) := applied (P.old o) (P.new o) P.ls
def route (o : Ω) := active P.ls (P.path o)
def μ := activations P.p P.valid
def total (o : Ω) := ∑ w, P.p w * P.L o w

theorem perm (o : Ω) (a : W → Bool) : (P.order o a).Perm D.order := by
  rw [← P.origin o]
  exact Pieces.perm (P.old o) (P.new o) P.ls (P.permute o) a

def prices (o : Ω) (a : W → Bool) :=
  coefficient D.A r (A.V o).f (P.order o a)

theorem lift (o : Ω) (a : W → Bool) :
    IsLift D.A r (A.V o).f (P.prices o a) ∅ (P.order o a) := by
  have hp := Competitor.partition_of_perm D (P.perm o a)
  obtain ⟨b, hb⟩ := exists_lift D.A r (A.V o).f ∅ (hp.pairwise D.A)
  exact lift_congr D.A r hb (fun x _ => coordinate_eq r D (P.perm o a) hb x)

theorem telescope (o : Ω) (a : W → Bool) :
    Telescopes r (A.V o).f (P.sites o) (P.route o a) (P.prices o a) (A.V o).b := by
  intro x
  have he := Pieces.sum_changes D.A (P.old o) (P.new o) P.ls r (A.V o).f x
    (P.sites o) (P.path o) a ∅ P.nodup (P.permute o)
    (fun w _ => by rw [empty_union]; exact P.changes o w x)
  rw [P.origin o] at he
  rw [← coordinate_eq r D (.refl _) (A.V o).lift]
  exact he

theorem tariff (o : Ω) :
    Tariff (P.sites o) (A.V o).f P.μ (P.route o) (P.dist o) (P.d o) (P.total o) :=
  independent_tariff _ _ _ P.ls (P.path o) P.p P.nodup P.full P.valid
    (A.V o).submodular ((s.positive _).trans_le (P.floor o)) (P.length o)
      (P.L o) (P.cost o) le_rfl

def batches (o : Ω) := (P.tariff o).batch
def Payment (u : ℤ) := ∀ o ∈ A.ν.support, P.total o ≤ s.p u * A.B o
variable {u : ℤ}

theorem scalar (hb : P.Payment u) (o : Ω) (ho : o ∈ A.ν.support) :
    P.total o / P.d o ≤ s.p (32000321 + u) * A.B o := by
  rw [div_le_iff₀ ((s.positive _).trans_le (P.floor o))]
  refine (hb o ho).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (P.floor o)
    (mul_nonneg (s.nn _) (A.nonneg o ho))))
  rw [mul_right_comm, s.mul, show 32000321 + u + -32000321 = u by omega]

def setting (hb : P.Payment u) : A.Setting (W → Bool) where
  μ := P.μ
  π := P.order
  b := P.prices
  orders o _ a _ := P.perm o a
  prices o _ a _ := P.lift o a
  R := s.p (32000321 + u)
  R_nonneg := s.nn _
  signed o ho := by
    rw [← telescoping_mean r (A.V o).f (A.V o).b (P.batches o) (A.V o).submodular
      P.μ (P.prices o) (P.route o) (fun a _ => P.telescope o a) (P.tariff o).balance]
    exact (P.batches o).signed r (A.V o).submodular fun k =>
      ((P.tariff o).scalar k).trans (P.scalar hb o ho)

theorem setting_cap (hb : P.Payment u) (ha : A.Positive) (hu : u ≤ 384) :
    ((P.setting hb).family ha).R ≤ s.p 32000705 :=
  s.mono (show 32000321 + u ≤ 32000705 by omega)

end LinearPlan
end
end SFM.InternalPrice
