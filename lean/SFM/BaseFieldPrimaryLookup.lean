module

public import SFM.BaseFieldPrimaryMeasured
public import SFM.RepairPortInverse
public import SFM.InternalPriceInstallFits

/-!
# A common comparison lookup for all trials of an unchanged primary window

The admitted comparisons use one list at the new visit. Replacing
every ordinal by its old atom name gives a single compatible choice
of phases for the entire previous list.
-/

@[expose] public section
namespace SFM.Repair.Port
open Finset BaseField InternalPrice.Install
open scoped Classical
noncomputable section

theorem castWord_pool {r r' : ℕ} {β : Type} [Fintype β] (he : r = r')
    (a : β → Word r) (a' : β → Word r')
    (ha : ∀ i, castWord he (a i) = a' i) :
    castWord he (pool a) = pool a' := by
  subst r'
  change ∀ i, a i = a' i at ha
  exact congrArg pool (funext ha)

theorem map_word_pool {r : ℕ} {β α ι : Type} [Fintype β]
    (a : β → Word r) (g : Instruction (Fin r) (Fin r) → Instruction α ι) :
    pool (fun i => (a i).map g) = (pool a).map g := by
  unfold pool
  rw [List.map_flatMap]

end
end SFM.Repair.Port

namespace SFM.LiveProgress.Reset.Projection.SamePrimary
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch
open Repair Repair.Port BaseField BaseField.Windows FiniteMenu.Catalogue InternalPrice.Install
open FilterMesh FilterPilot
open scoped Classical
noncomputable section

variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Budget.Scale} {n m d A : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T R' T' : E.Row}
    {Z Z' : Finset (Index m)}
    {W : E.Watch R T Z} {Y : E.Watch R' T' Z'}
    {g g' : Ground m} {J : Projection W g} {J' : Projection Y g'}
    {k k' : E.SlotIndex} {D : Design W.current k n d} {D' : Design Y.current k' n d}
    {w : Window (Index m) d} (p : SamePrimary J J' D D' w)


variable (x : Region (FilterMesh.width w.1) w.2 J.active.layout.q) (x' : Region (FilterMesh.width w.1) w.2 J'.active.layout.q)
    (hA : 0 < A) {β : Type} [Fintype β] (t : β → ℝ × Fin (phases d))
    (hs : Fintype.card (Fin g.size) ≤ n) (hs' : Fintype.card (Fin g'.size) ≤ n)

include p

variable (ρ : Labels (Fin n) (Fin m))
  {paid : List (Addr n)} {S : Finset Ω} {f : Ω → Addr n → ℝ}

local notation "h₀" => FilterMesh.width (Sigma.fst w)
local notation "L₁" => wire J h₀ (Sigma.snd w) x
local notation "L₂" => wire J' h₀ (Sigma.snd w) x'
local notation "T₁" => fun i => D.primaryDesign J.active (Sigma.fst w) x hA (t i) hs
local notation "T₂" => fun i => D'.primaryDesign J'.active (Sigma.fst w) x' hA (t i) hs'
local notation "a₁" => fun i => Scene.Design.acts (Chart.choose (D.primaryChart J.active (Sigma.fst w) x hA (t i) hs))
local notation "a₂" => fun i => Scene.Design.acts (Chart.choose (D'.primaryChart J'.active (Sigma.fst w) x' hA (t i) hs'))
local notation "π₁" => RestrictionAudit.expand (compose ρ g.labels)
local notation "π₂" => RestrictionAudit.expand (compose ρ g'.labels)

set_option maxHeartbeats 1400000 in
theorem lookup_pools :
    pool (fun i => ((T₁) i).acts) = (pool a₁).map (fun I => ((L₁).push I).anchor) ∧
    pool (fun i => ((T₂) i).acts) = (pool a₂).map (fun I => ((L₂).push I).anchor) ∧
    castWord (p.clean.window_size h₀ w.2) (pool a₁) = pool a₂ := by
  refine ⟨?_,?_,?_⟩
  · simp only [D.primary_acts]
    exact map_word_pool _ _
  · simp only [D'.primary_acts]
    exact map_word_pool _ _
  · apply castWord_pool
    intro i
    exact castWord_congr Chart.size (fun C => C.choose.acts)
      (p.chart_eq x x' hA (t i) hs hs') _

set_option maxHeartbeats 1600000 in
theorem pull_primary {l : List (Instruction (Fin g'.size) J'.active.Index)}
    (hpool : pool (fun i => ((T₂) i).acts) ⊆ l)
    (U : Lookup J'.active.layout.A π₂ l paid)
    (hU : ∀ o ∈ S, ∀ I : Instruction (Fin g'.size) J'.active.Index, I.anchor ∈ l →
      I.cost J'.active.layout.A (table (compose ρ g'.labels) (f o)) (U.phase I) ≤
      I.target J'.active.layout.A (table (compose ρ g'.labels) (f o))) :
    ∃ V : Lookup J.active.layout.A π₁ (pool (fun i => ((T₁) i).acts)) paid,
      HEq (stored V.phase ∘ (L₁).push) (stored U.phase ∘ (L₂).push) ∧
      ∀ o ∈ S, ∀ I : Instruction (Fin g.size) J.active.Index,
        I.anchor ∈ pool (fun i => ((T₁) i).acts) →
        I.cost J.active.layout.A (table (compose ρ g.labels) (f o)) (V.phase I) ≤
        I.target J.active.layout.A (table (compose ρ g.labels) (f o)) := by
  obtain ⟨ha,hb,hc⟩ := p.lookup_pools x x' hA t hs hs'
  rw [ha]
  rw [hb] at hpool
  exact pull_lookup L₁ L₂ (p.clean.window_size h₀ w.2)
    (p.clean.address h₀ w.2 ρ x x') (wire_injective J h₀ w.2 x)
    _ _ hc hpool U hU

set_option maxHeartbeats 1300000 in
theorem transfer_pool {paid' : List (Addr n)} {S' : Finset Ω}
    (hh : paid ⊆ paid') (hw : S' ⊆ S)
    (hok : Funded J.active.layout.A π₁ (pool (fun i => ((T₁) i).acts))
      paid S (fun o => table (compose ρ g.labels) (f o))) :
    Funded J'.active.layout.A π₂ (pool (fun i => ((T₂) i).acts))
      paid' S' (fun o => table (compose ρ g'.labels) (f o)) := by
  obtain ⟨ha,hb,hc⟩ := p.lookup_pools x x' hA t hs hs'
  rw [hb]
  rw [ha] at hok
  exact p.clean.transferred h₀ w.2 ρ x x' _ _ hc (List.Subset.refl _) hh hw hok

end
end SFM.LiveProgress.Reset.Projection.SamePrimary
