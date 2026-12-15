module

public import SFM.RepairBinRep

/-!
# Replaying a calibrated bin on a later quotient

The physical addressing map, priority comparisons, target rule,
signature representatives and key comparisons are all consequences of
a common snapshot and stable class membership inside that snapshot.
The old accuracy guarantee is reused verbatim at the new history.
-/

@[expose] public section
namespace SFM.Repair.Chart

open Finset Phases Phases.Scores MeasuredSample Mesh CountSort
open scoped Classical
noncomputable section

variable {α Ω Ψ ι Z γ δ β : Type} [Fintype α] [Fintype Ω] [Fintype Ψ]
    [Fintype Z] [Fintype ι] [DecidableEq α] [DecidableEq ι]
    [DecidableEq Ω] [DecidableEq Ψ] [DecidableEq β] [LinearOrder γ]
    {c : Chart α Ω ι Z} {d : Chart α Ψ ι Z}
    {proj : Finset α → Finset β}
    (hpj : ∀ f, IsSubmodular f → IsSubmodular (f ∘ proj))
    (p : α ↪ γ) (ρ : ℕ → ℝ) (w : ℝ) (target : Option ι ↪ δ)

def model (c : Chart α Ω ι Z) (hpj : ∀ f, IsSubmodular f → IsSubmodular (f ∘ proj))
    (p : α ↪ γ) (ρ : ℕ → ℝ) (w : ℝ) (target : Option ι ↪ δ) :=
  Bin.ofScores c.active c.θ c.b c.e (proj ∘ c.birth.lift c.T c.o)
    (fun f hf => c.birth.lift_submodular c.T c.o (hpj f hf)) (c.wire.trans p)
    target (c.membersAt p ρ w)

omit [Fintype ι] [DecidableEq ι] in
theorem Same.order (he : c.Same d) (p : α ↪ γ) (i j : ι) :
    c.active.source c.θ c.e (c.wire.trans p) i <
      c.active.source c.θ c.e (c.wire.trans p) j ↔
    d.active.source d.θ d.e (d.wire.trans p) i <
      d.active.source d.θ d.e (d.wire.trans p) j := by
  have hh : c.active.restrictCount c.θ c.e i = c.active.restrictCount c.θ c.e j ↔
      d.active.restrictCount d.θ d.e i = d.active.restrictCount d.θ d.e j := by
    have := he.keys i j
    have := he.keys j i
    omega
  simp only [source, sorted_lt, Function.comp_apply, he.positions, hh, he.keys, he.wire]

omit [Fintype ι] in
theorem Same.transfer (he : c.Same d) :
    SameBin (c.model hpj p ρ w target) (d.model hpj p ρ w target) := by
  refine ⟨?_, he.order p, rfl, he.reps p ρ w, he.keys⟩
  funext U
  change proj (c.birth.lift c.T c.o (earlier (c.active.raw .bin c.θ) c.b ∪ U.map c.e)) =
    proj (d.birth.lift d.T d.o (earlier (d.active.raw .bin d.θ) d.b ∪ U.map d.e))
  rw [c.address, d.address, he.selection]

variable [Fintype β] [LinearOrder δ] {L R k : ℕ}
    {h : History β} {a : Bin.Records ι} {f : Table β}

theorem Same.replay (he : c.Same d)
    (ha : (c.model hpj p ρ w target).Stocked L R k h a) :
    ∃ a' : Bin.Records ι, (d.model hpj p ρ w target).Stocked L R k h a' ∧
      ∀ f, (c.model hpj p ρ w target).Correct f a L →
        (d.model hpj p ρ w target).Correct f a' L :=
  ⟨_, (he.transfer hpj p ρ w target).stocked ha,
    fun _ => (he.transfer hpj p ρ w target).correct⟩

end
end SFM.Repair.Chart
