module

public import SFM.LiveProgressStripChoice

/-!
# Replaying a paid sparse word on a clean window

The new lookup is pulled through the two physical address maps before
running the old decision rule. This handles changes in phases caused by
overlaps with other paid words.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Projection
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch
open Sparse.Parity
open scoped Classical
noncomputable section

variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Budget.Scale} {n m : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T R' T' : E.Row} {Z Z' : Finset (Index m)}
    {W : E.Watch R T Z} {Y : E.Watch R' T' Z'} {g g' : Ground m}
    {J : Projection W g} {J' : Projection Y g'}
    {d : ℕ} {k k' : E.SlotIndex}
    {D : Design W.current k n d} {D' : Design Y.current k' n d}
    {j : Design.Entries (Index m) E.SlotIndex n}
    {i : D.Groups j} {i' : D'.Groups j} {w : Rows (n^2)}
    (p : SameStrip J J' D D' j i i' w)
    (ρ : Labels (Fin n) (Fin m))

local notation "H₀" => Design.height D j i
local notation "H₁" => Design.height D' j i'
local notation "q₀" => J.active.layout.q
local notation "q₁" => J'.active.layout.q
local notation "x₀" => number (Prod.snd i) w
local notation "x₁" => number (Prod.snd i') w
open Repair Repair.Port BaseField FiniteMenu.Catalogue InternalPrice

namespace SameStrip

variable {M : FiniteMenu.Global n} {f : Ω → Addr n → ℝ}
  {paid : List (Addr n)} {rows : Finset Ω}
  {A : D.Plans J.active} {B : D'.Plans J'.active}
  (hs : (A j).strips i w = (B j).strips i' w)
variable {b : ℕ} (S : Sparse.Subdivision s b)
    (hc : 2 * Boost.distortion (Fintype.card (Index m)) ≤ s.p 1)
    (hz : Fintype.card (Fin g.size) ≤ n) (hz' : Fintype.card (Fin g'.size) ≤ n)
    (h : InformationCost.Large s n) (hsize : b = h.split_rate.choose) (hg : p.Guard h)
    (v : BaseField.Windows.Region (D.height j i) (number i.2 w) J.active.layout.q)
    (v' : BaseField.Windows.Region (D'.height j i') (number i'.2 w) J'.active.layout.q)

include p hs h hsize hg

set_option maxHeartbeats 800000 in
theorem permit
    (src : Design.Source (k := k) J.active M f (compose ρ g.labels) paid rows)
    (a : Word (windowNames J H₀ x₀).length)
    (ha : StripWord (J := J) (D := D) (j := j) (i := i) (w := w)
      ρ M f paid rows A S hc hz (cables J H₀ x₀ v) a) :
    D'.StripPermit J'.active M f (compose ρ g'.labels) paid rows B S hc hz' j i' w := by
  let v' := p.labels v
  let U := cables J H₀ x₀ v
  let U' := cables J' H₁ x₁ v'
  let a' := castWord p.size a
  have he := p.address ρ v v'
  obtain ⟨funded,replay⟩ := ha
  refine ⟨anchors U' a',?_,?_⟩
  · exact transfer_word U U' a a' p.size rfl he (List.Subset.refl _)
      (List.Subset.refl _) (Finset.Subset.refl _) funded
  intro X' pool hb W' hw
  obtain ⟨site,r,⟨F⟩⟩ := src X'.μ X'.m X'.keep X'.longer X'.site.reply
  let X : Design.Inspection (k := k) J.active M f (compose ρ g.labels) paid rows :=
    ⟨X'.μ,X'.m,X'.keep,X'.longer,site,r,F⟩
  obtain ⟨W₀,hp,hw₀⟩ := U.pull_lookup U' p.size he (wire_injective J _ _ v)
    a a' rfl hb W' hw
  exact p.choice ρ (A := A) (B := B) hs X X' (Finset.Subset.refl _)
    S hc hz hz' h hsize hg v v' (τ := W₀.phase) (τ' := W'.phase) hp
    (a := a) (a' := a') rfl (replay X (anchors U a) (List.Subset.refl _) W₀ hw₀) hb

end SameStrip
end
end SFM.LiveProgress.Reset.Projection
