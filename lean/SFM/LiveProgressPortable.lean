module

public import SFM.LiveProgressPortableWord
public import SFM.SparsePermitWord
public import SFM.BaseFieldProxyPermitWord

/-!
# Reusable sparse permits from paid launch candidates

The funded list can include anchors shared with other pilots.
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

variable (B : D.Launches J.active U (strips J D) h.split_rate.choose_spec.1)
    (word : D.PilotWord J.active U)
    {localActs : List (BaseField.Instruction (Fin g.size) J.active.Index)}

set_option maxHeartbeats 650000 in
theorem purchased
    (hl : l ⊆ paid) (hsub : rows ⊆ ν.support)
    (safe : ∀ o ∈ rows, ¬ B.trials.bad word o)
    (funded : Design.Funded J.active f (compose ρ g.labels) paid rows localActs)
    (j : Design.Entries (Index m) E.SlotIndex n) (i : D.Groups j) (w : Rows (n^2))
    (ready : ∀ x t,
      let K := D.wordJob J.active (strips J D) h.split_rate.choose_spec.1 B.sized
        (h.boost hv) ((Fintype.card_fin _).le.trans (g.size_le.trans hm))
        B.strips word.2.1 word.2.2 j i w x t
      K.T.acts ⊆ localActs ∧
        ∃ reads, K.Receipts (expand (compose ρ g.labels)) M reads ∧ reads ⊆ paid) :
    PortableStrip J D M f ρ paid rows h hm hv j i w := by
  apply of_word h hm hv (Design.source_of paid rows U hl hsub) j i w
  intro v
  exact B.permit_word word (h.boost hv) ((Fintype.card_fin _).le.trans (g.size_le.trans hm))
    h hv hl hsub safe funded j i w ready v

set_option maxHeartbeats 650000 in
theorem proxy_purchased
    (hl : l ⊆ paid) (hsub : rows ⊆ ν.support)
    (safe : ∀ o ∈ rows, ¬ B.trials.bad word o)
    (funded : Design.Funded J.active f (compose ρ g.labels) paid rows localActs)
    (j : Design.Entries (Index m) E.SlotIndex n) (i : D.Groups j) (w : Rows (n^2))
    (ready : ∀ x t,
      let K := D.wordJob J.active (strips J D) h.split_rate.choose_spec.1 B.sized
        (h.boost hv) ((Fintype.card_fin _).le.trans (g.size_le.trans hm))
        B.strips word.2.1 word.2.2 j i w x t
      K.T.acts ⊆ localActs ∧
        ∃ reads, K.ProxyReceipt h.split_rate.choose (expand (compose ρ g.labels)) M reads ∧ reads ⊆ paid) :
    PortableStrip J D M f ρ paid rows h hm hv j i w := by
  apply of_word h hm hv (Design.source_of paid rows U hl hsub) j i w
  intro v
  exact B.proxy_permit_word word (h.boost hv) ((Fintype.card_fin _).le.trans (g.size_le.trans hm))
    h hv hl hsub safe funded j i w ready v

end PortableStrip
end
end SFM.LiveProgress.Reset.Projection
