module

public import SFM.CenterUpdateLeader
public import SFM.EpochCountsBoard

/-!
# Center and layout after a completed graph sweep

The temporary restriction and its normalized retained distances
determine the actual active labels. The calibration and padded
measurement results therefore apply directly to a marked controller
row, independently of whether this row is a reset.
-/

@[expose] public section
namespace SFM.Prior.Control.Frozen
open Finset Budget Movement Resample RestrictionAudit
open EpochCounts (Grid)
open CenterUpdate.Host.Epoch (Projection)
open scoped Classical
noncomputable section

variable {n : ℕ} {ι : Type} [Fintype ι] {g : Ground n} {s : Scale} {D : Grid s n}
    (F : Frozen s D ι g) (X : ι → SetAt n) (b t : ℕ) (ν : Law ι) (A : Epoch g ι)

theorem named_ordinary (i j : Index g.size) :
    ((EpochCounts.Ground.names g).first (bits X) ν).d i j =
      distance ν X (g.origin i) (g.origin j) :=
  (distance_eq ν X _ _).symm

theorem checked_birth (hn : 2 ≤ n) (ha : s.n = (n : ℝ))
    (hp : (Ticks.History.matchingFactor n : ℝ)^4 ≤ s.p 1)
    (h : g.Separated (distance F.μ X) (s.p (-32000032))) : F.Open X := by
  refine ⟨hn,ha,hp,fun i j hij => ?_⟩
  rw [named_ordinary]
  exact h i j hij

theorem named_distance (hp : 1/2 ≤ prob ν.p A.keep) :
    ((EpochCounts.Ground.names g).visit (bits X) ν A.keep hp).raw = A.distance X ν := by
  funext i j
  change gap A.keep (bits X (g.origin i)) (bits X (g.origin j)) ν.p / _ =
    gap A.keep (bits (Epoch.birth g X) i) (bits (Epoch.birth g X) j) ν.p / _
  rw [show bits (Epoch.birth g X) i = bits X (g.origin i) from funext (Epoch.birth_bit X i),
    show bits (Epoch.birth g X) j = bits X (g.origin j) from funext (Epoch.birth_bit X j)]
  rfl

theorem checked_live (hv : F.Valid t)
    (hl : ((EpochCounts.Ground.names g).now (bits X) F.μ ν D F.ledger b t).Live t)
    (ha : A.admitted ν s)
    (hf : ∀ i j : Index g.size,
      |distance ν X (g.origin i) (g.origin j) - distance F.μ X (g.origin i) (g.origin j)| ≤
        s.p (-4) * distance F.μ X (g.origin i) (g.origin j))
    (hv' : A.Valid X ν.p) (hs : A.Stable X ν s) : F.Live X b t ν A.keep := by
  refine ⟨hv,hl,ha,A.retained_half ν s ha,fun i j => ?_,?_⟩
  · have hh := hf i j
    rw [distance_eq,distance_eq] at hh
    exact hh
  · unfold CenterUpdate.Visit.Floor
    rw [named_distance]
    intro i j hn
    refine A.distance_floor X ν hv' (fun _ h => h) hs ?_
    intro he
    exact hn (by rw [Epoch.distance,A.joint_zero X ν hv' (fun _ h => h) he,zero_div])

variable (h : F.Open X) (v : F.Live X b t ν A.keep) {R : (F.epoch X b h).Row}
    (W : (F.epoch X b h).Watch R (F.row X b t ν A.keep h v) (F.mark X b t ν A.keep h v).old)

theorem projection (hv : A.Valid X ν.p) (hs : A.Stable X ν s) : Projection W A.live := by
  have he : (F.row X b t ν A.keep h v).visit.raw = A.distance X ν :=
    named_distance X ν A v.half
  refine ⟨⟨rfl,rfl⟩,?_,?_,((F.row X b t ν A.keep h v).host F.sheet).single F.old _⟩
  · rw [he]
    intro i
    rw [Epoch.distance,A.joint_zero X ν hv (fun _ h => h) (by simp [Ground.leader]),zero_div]
  · rw [he]
    exact hs

end
end SFM.Prior.Control.Frozen
