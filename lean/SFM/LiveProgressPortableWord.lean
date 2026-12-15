module

public import SFM.LiveProgressPortableBlank
public import SFM.LiveProgressStripPermit

/-!
# A single sparse word remains usable on every guarded copy of its row
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Projection
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch
open Sparse.Parity
open scoped Classical
noncomputable section

variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Budget.Scale} {n m : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T : E.Row} {Z : Finset (Index m)}
    {W : E.Watch R T Z} {g : Ground m}
    {J : Projection W g}
    {k : E.SlotIndex}
    {D : Design W.current k n (mesh s)} {ρ : Labels (Fin n) (Fin m)}
    {M : FiniteMenu.Global n} {f : Ω → FiniteMenu.Catalogue.Addr n → ℝ}
    {l paid : List (FiniteMenu.Catalogue.Addr n)} {rows : Finset Ω}
    {ν : SlabSlack.Law Ω}
    {site : Site ν f M.target l (compose ρ g.labels) J.active.layout}
    {r : Fin g.size ↪ ℕ} {U : site.Measurements r (Design.scale J.active k)}
    (h : InformationCost.Large s n) (hm : m ≤ n) (hv : Fintype.card (Index m) ≤ n+2)

namespace PortableStrip

open Repair.Port SameStrip

set_option maxHeartbeats 650000 in
theorem of_word
    (src : Design.Source (k := k) J.active M f (compose ρ g.labels) paid rows)
    (j : Design.Entries (Index m) E.SlotIndex n) (i : D.Groups j) (w : Rows (n^2))
    (ready : ∀ v : Region (D.height j i) i.2 w J.active.layout.q,
      ∃ a : Word (windowNames J (D.height j i) (number i.2 w)).length,
      StripWord (J := J) (D := D) (j := j) (i := i) (w := w)
        ρ M f paid rows (strips J D) h.split_rate.choose_spec.1 (h.boost hv)
          ((Fintype.card_fin _).le.trans (g.size_le.trans hm))
          (cables J (D.height j i) (number i.2 w) v) a) :
    PortableStrip J D M f ρ paid rows h hm hv j i w := by
  intro _ _ _ _ g' J' _ D' i' p guard
  have hz := (Fintype.card_fin _).le.trans (g.size_le.trans hm)
  have hz' := (Fintype.card_fin _).le.trans (g'.size_le.trans hm)
  by_cases he : Nonempty (Region (D.height j i) i.2 w J.active.layout.q)
  · obtain ⟨v⟩ := he
    obtain ⟨a,ha⟩ := ready v
    exact p.permit ρ (A := strips J D) (B := strips J' D')
      (p.canonical (survey J D) (survey J' D'))
      h.split_rate.choose_spec.1 (h.boost hv) hz hz' h rfl guard v src a ha
  · exact D'.blank_strip J'.active M f (compose ρ g'.labels) paid rows
      (strips J' D') h.split_rate.choose_spec.1 (h.boost hv) hz' j i' w
      (fun ⟨v'⟩ => he ⟨p.labels.symm v'⟩)

end PortableStrip
end
end SFM.LiveProgress.Reset.Projection
