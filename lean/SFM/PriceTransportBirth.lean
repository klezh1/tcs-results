module

public import SFM.PriceTransportSource
public import SFM.LiveProgressReprice
public import SFM.RepairSignals

/-!
# Reading the original price record with the current atom names

No decision is repeated. The dummy symbol is fixed by the change
of names, so the same map carries both real coordinates and the
balancing coordinate of the signed sample.
-/

@[expose] public section
namespace SFM.PriceTransport.Register
open Finset Slab
open scoped Classical
noncomputable section

variable {n : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem reindex (a : Draw n ι) (e : ι ≃ κ) (f : MeasuredSample.Table (Fin n))
    {g : ι → ℝ} {g' : κ → ℝ} (hg : ∀ i, g i = g' (e i)) :
    ∑ i, |balanced g' i - (a.relabel (Option.map e)).mean f i| =
      ∑ i, |balanced g i - a.mean f i| := by
  let r := Equiv.optionCongr e
  have hb (i : Option ι) : balanced g' (r i) = balanced g i := by
    cases i with
    | none =>
      change -(∑ k, g' k) = -(∑ k, g k)
      rw [← e.sum_comp g']
      simp only [hg]
    | some i => exact (hg i).symm
  rw [← r.sum_comp (fun i => |balanced g' i - (a.relabel (Option.map e)).mean f i|)]
  exact sum_congr rfl fun i _ => congrArg abs
    (congrArg₂ (· - ·) (hb i) (a.relabel_mean r.toEmbedding f i))

end
end SFM.PriceTransport.Register

namespace SFM.CenterUpdate.Host.Epoch.Projection

open Finset Budget RestrictionAudit Repair Repair.Dyadic Repair.Phases
open PriceTransport LiveProgress LiveProgress.Reset MeasuredSample InformationCost
open scoped Classical
noncomputable section

variable {L Ω κ : Type} [Fintype L] [Fintype Ω] [Fintype κ] [DecidableEq κ]
    {s : Budget.Scale} {n m : ℕ} {E : Host.Epoch s n (Index m) L Ω}
    {R T : E.Row} {Z : Finset (Index m)}
    {W : E.Watch R T Z} {g : Ground m} (J : Projection W g)
    {k : E.SlotIndex} (D : Design W.current k n (mesh s)) (ρ : Labels (Fin n) (Fin m))
    (B : PriceTransport.Model (Fin m) (Fin n) ℕ κ (Field m (mesh s)))
    (U : Finset (Fin m)) (j : ℕ)

local notation "V" => J.priceVisit D ρ B U j
local notation "dist" => boosted J.active k (s.p (-14912000))

variable {α ι σ : Type} [Fintype α] [Fintype ι] [Fintype σ] [DecidableEq α] [DecidableEq ι]
    {A : Slab.Layout α ι σ} {r : α ↪ ℕ} {t : Slab.Scale ι} {e : J.active.Index ≃ ι}
    {w : Field m (mesh s) → ι → ℝ} {a : B.Bank (mesh s)} {z : Setup.Stamp (Fin n)}
    {l : History (Fin n)}

theorem price_listed (hr : (V).Ready l a z) :
    (J.model D ρ).sample ((V).schedule a) z ∈ Register.original n m (mesh s) J.active.Index := by
  unfold Register.original
  rw [← J.priority_eq D ρ]
  exact Model.sample_mem (mem_singleton_self _) le_rfl le_rfl hr.accepts

def price_source {O : Type} (F : Frame A r t O) (x : O → Table (Fin n))
    (h : Large s n) (hm : Fintype.card (Index m) ≤ n+2) (hm' : m ≤ n)
    (hv : (V).Valid) (hr : (V).Ready l a z)
    (hf : ∀ o ∈ F.ν.support, IsSubmodular (x o))
    (hg : ∀ o ∈ F.ν.support, (V).Good (x o) a z)
    (hc : ∀ o ∈ F.ν.support, F.M o = z.cost (x o))
    (he : ∀ o ∈ F.ν.support, Evaluates (J.model D ρ) dist t e w (x o) (F.V o)) :
    Register.Source s n m x l F := by
  have ha : Fintype.card (Fin m) ≤ n := (Fintype.card_fin _).le.trans hm'
  have hi := Model.Visit.birth_size (J.model D ρ) hm'
  have hd := Threshold.mesh_code h D.tick
  let d := (J.model D ρ).sample ((V).schedule a) z
  refine ⟨d.relabel (Option.map e),_,_,
    PairDraw.relabel_timed (hr.accepts.timed hv.rate (price_factor_pos n)) (Option.map e),
    Threshold.calls h ha,Repair.Limits.price_bits h (Nat.le_succ_of_le ha) (Nat.le_succ_of_le hi)
      (model_count h hm) D.tick,
    Register.birth_mem hd (g.size_le.trans hm') (J.price_listed D ρ B U j hr) (Option.map e),?_,?_⟩
  · intro o ho i
    rw [hc o ho]
    have ht := hr.accepts.bound hv.rate (J.model_geometry D ρ) (price_extent h hm) (hf o ho) i
    dsimp only at ht
    rw [(he o ho).cost] at ht
    exact ht
  · intro o ho
    rw [hc o ho,Register.reindex d e (x o) (he o ho).price]
    exact hr.accepts.bias hv.rate (J.model_geometry D ρ) (price_extent h hm) (hf o ho)
      (J.model_fine D ρ) (Threshold.bias h D.tick (price_factor_pos n)) (s.nn _)
      (hg o ho).bank (hg o ho).success

end
end SFM.CenterUpdate.Host.Epoch.Projection
