module

public import SFM.MeasuredSampleAtlasPolicy
public import SFM.RepairModelBatch

/-!
# A bank of calibrated bins on all installed meshes

Each mesh is charged by its own number of distinct stored names.
The signals and failure budget add over meshes exactly as the query
costs do. The physical prefix queries used by all trial phases are
paid independently in the simultaneous batch.
-/

@[expose] public section
namespace SFM.PriceTransport

open Finset MeasuredSample MeasuredSample.Mesh MeasuredSample.Mesh.Bin
open Repair Repair.Phases Repair.Phases.Scores
open scoped Classical
noncomputable section

namespace Ticket

variable {β : Type} [Fintype β] [DecidableEq β] {h : History β} {N : ℕ}
    {Y : Fin N → Type}
    {E : ∀ i, History β → Y i → Prop} {P : ∀ i, Table β → Y i → Prop}

/-- Add setup charges and alarm budgets over a dependent vector of levels. -/
theorem vector (w : ℕ → ℕ) (q b r : ℕ) (δ : ℝ) (d : ∀ i, Y i)
    (hv : ∀ i : Fin N, ∃ v, Timed h (w i * q) (w i * b) (Ticket (E i)) v ∧
      ∀ f, IsSubmodular f → v f (miss (P i f)) ≤ (w i : ℝ) * (r * δ)) :
    ∃ v : Goal β (∀ i, Y i), Timed h (∑ i ∈ range N, w i * q) (∑ i ∈ range N, w i * b)
      (Ticket (fun l a => ∀ i, E i l (a i))) v ∧
      ∀ f, IsSubmodular f → v f (miss (fun a => ∀ i, P i f (a i))) ≤
        ((∑ i ∈ range N, w i * r : ℕ) : ℝ) * δ := by
  obtain ⟨v,ht,ha⟩ := collect univ d (q := fun i => w i * q)
    (b := fun i => w i * b) (E := E) (P := P)
    (ε := fun i => (w i : ℝ) * (r * δ)) (fun i _ => hv i)
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  have he : collected univ d E = fun l a => ∀ i, E i l (a i) := by
    funext l a
    simp [collected]
  rw [he] at ht
  refine ⟨v,ht,fun f hf => ?_⟩
  have hp : correct univ P f = fun a => ∀ i, P i f (a i) := by
    funext a
    simp [correct]
  rw [← hp, ← Fin.sum_univ_eq_sum_range, Nat.cast_sum, sum_mul]
  simpa only [Nat.cast_mul,mul_assoc] using ha f hf

end Ticket

namespace Model

variable {α β γ ι Z : Type} [Fintype α] [Fintype β] [Fintype ι] [Fintype Z]
    [DecidableEq α] [DecidableEq β] [DecidableEq ι] [LinearOrder γ]
    (A : Model α β γ ι Z)
    {N m L J R k : ℕ} {h l : History β} {C : ℝ}

abbrev Bank (N : ℕ) := ∀ i : Fin (N+1), A.Book i

def Banked (N L R k : ℕ) (h : History β) (a : A.Bank N) :=
  ∀ i : Fin (N+1), A.Stores i L R k h (a i)

def Accurate (N L : ℕ) (f : Table β) (a : A.Bank N) :=
  ∀ i : Fin (N+1), A.Calibrated i L f (a i)

theorem Banked.mono {A : Model α β γ ι Z} {a : A.Bank N}
    (hs : A.Banked N L R k h a) (hl : h ⊆ l) : A.Banked N L R k l a :=
  fun i => (hs i).mono hl

theorem installBank (u : Rate ι m L J C) (hR : 16 ≤ R) (hk : (L : ℝ)*C ≤ k) :
    ∃ v, Timed h (A.namesCharge N (maxSetup L R k (Rows.cardinal Z)))
      (A.namesCharge N (maxSetupBits m L R k (Rows.cardinal Z)))
      (Ticket (A.Banked N L R k)) v ∧
      ∀ f, IsSubmodular f → v f (miss (A.Accurate N L f)) ≤
        A.namesCharge N (Rows.cardinal Z) * (m : ℝ)^(-C) :=
  Ticket.vector (N := N+1) (Y := fun i => A.Book i)
    (E := fun i => A.Stores i L R k) (P := fun i => A.Calibrated i L)
    (fun n => (Bins.catalogue (A.before n)).card)
    (maxSetup L R k (Rows.cardinal Z)) (maxSetupBits m L R k (Rows.cardinal Z))
    (Rows.cardinal Z) ((m : ℝ)^(-C)) (fun i x _ => emptyRecord (A.archiveType i x))
    (fun _ => A.installAtlas u hR hk)

end Model
end
end SFM.PriceTransport
