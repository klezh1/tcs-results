module

public import SFM.CenterUpdateView

/-!
# Reading an older geometry in the current epoch

Across installations the birth law is fixed. Rebuilding both old
rows in the current epoch lets the maintenance arguments compare
actual slots and fields on one common type. The reduction lemma
applies to arbitrary observations of the projection and design.
-/

@[expose] public section
namespace SFM.Prior.Control.MemoryAt.View
open Finset RestrictionAudit InformationCost LiveProgress
open EpochCounts (Grid)
open CenterUpdate.Host.Epoch (Projection mesh)
open scoped Classical
noncomputable section

variable {n : ℕ} {ι : Type} [Fintype ι] {s : Budget.Scale} {G : Grid s n}
    {g : Ground n} {X : ι → SetAt n} {b : ℕ}
    {A W A' W' : MemoryAt s G ι g} (P : View X b A W) (Q : View X b A' W')
    (he : A.base.μ = A'.base.μ) (h : Large s n)

theorem earlier : Q.birth.Watch (A'.asRow X b W Q.ready P.old (P.same.trans he))
    (A'.asRow X b A Q.ready P.ready he) (A.next X b P.ready).old := by
  rcases A with ⟨⟨μ,_,_,_⟩,_,_,_⟩
  rcases A' with ⟨⟨μ',_,_,_⟩,_,_,_⟩
  change μ = μ' at he
  subst μ'
  exact P.screen

theorem project : Projection (P.earlier Q he) A.E.live := by
  rcases A with ⟨⟨μ,_,_,_⟩,_,_,_⟩
  rcases A' with ⟨⟨μ',_,_,_⟩,_,_,_⟩
  change μ = μ' at he
  subst μ'
  exact P.projection

theorem prior_identity :
    ∀ i ∉ (A.next X b P.ready).old,
      (A'.asRow X b W Q.ready P.old (P.same.trans he)).visit.rep Q.birth.order i = i :=
  P.identity

def resident (h : Large s n) : Reset.Design (P.earlier Q he).current Q.birth.slot n (mesh s) :=
  (P.earlier Q he).installed (Q.palette h) P.count (P.prior_identity Q he)

abbrev Observe {s : Budget.Scale} {n : ℕ} (ι : Type) [Fintype ι]
    (g : Ground n) (live : Ground g.size) (β : Sort*) :=
  ∀ {E : CenterUpdate.Host.Epoch s n (Index g.size) (Index n) ι} {R T : E.Row}
    {Z : Finset (Index g.size)} {Y : E.Watch R T Z}, Projection Y live →
      Reset.Design Y.current E.slot n (mesh s) → β

theorem reduce {β : Sort*} (φ : Observe (s := s) ι g A.E.live β) :
    φ P.projection (P.design h) = φ (P.project Q he) (P.resident Q he h) := by
  rcases A with ⟨⟨μ,_,_,_⟩,_,_,_⟩
  rcases A' with ⟨⟨μ',_,_,_⟩,_,_,_⟩
  change μ = μ' at he
  subst μ'
  rfl

theorem advance (hp : A.marks X b = A'.base.old) :
    (A.next X b P.ready).old ⊆ (A'.next X b Q.ready).old :=
  A'.advance X b A Q.ready P.ready hp

theorem common : Reset.Projection.Common (P.resident Q he h) (Q.design h) :=
  (P.earlier Q he).common (Q.palette h) P.count (P.prior_identity Q he)
    Q.screen Q.count Q.identity

theorem depth_eq :
    (P.resident Q he h).sheets.depth = (Q.design h).sheets.depth :=
  (P.earlier Q he).depth_eq (Q.palette h) P.count (P.prior_identity Q he)
    Q.screen Q.count Q.identity

theorem former (k : Position G g) :
    (A'.asRow X b A Q.ready P.ready he).bundle k = A.piece X b k := by
  rcases A with ⟨⟨μ,_,_,_⟩,_,_,_⟩
  rcases A' with ⟨⟨μ',_,_,_⟩,_,_,_⟩
  change μ = μ' at he
  subst μ'
  rfl

theorem outside {k : Position G g} (hk : A.piece X b k = A'.piece X b k) :
    (P.earlier Q he).current.G.outside k = Q.screen.current.G.outside k :=
  (P.earlier Q he).low_outside Q.screen k ((P.former Q he k).trans hk)

end
end SFM.Prior.Control.MemoryAt.View
