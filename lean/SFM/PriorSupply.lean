module

public import SFM.PriorAcquire
public import SFM.FiniteMenuLedgerPacket
public import SFM.RestrictionAuditAffine

/-!
# From comparison records to the exact value-query bound

The grid and observation alphabet are fixed at the padded size. Only
the archived witnesses and the finite controller are chosen for the
prior. There is one cache flag. Any measurement that is still useful
has a receipt on the actual paid history.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Scale}
  {G : Grid s n} {C : Ground n → Type} {g : Ground n}

variable {M : FiniteMenu.Global n} {π : Input n ι} {b t : ℕ}
    {E E' : Epoch g ι} {f d : File s G ι C g} {B : Type} [Fintype B]
    {u v : Desk T G ι C} {hu : u.positive} {hn : 2 ≤ n}

variable {L : Inventory T G ι C}
    {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}


variable {h : Large s n} {A : Part T G ι C}
variable {l : List (SetAt n)}

def Equipped (M : FiniteMenu.Global n) (π : Input n ι) (h : Large s n)
    (A : Part T G ι C) (B : Type) [Fintype B] :=
  ∀ {t u hu b} {g : Ground n} {E : Epoch g ι} {f : File s G ι C g} {K}
    (R : Station (records A M π h).inventory M π h.two t u hu b E f K),
    R.restock ∧ R.recover B

theorem Equipped.physical {B : Type} [Fintype B]
    (H : Equipped M π h A B) (hm : M.Ready)

    (save : ∀ g, C g) :
    (records A M π h).inventory.Physical M B π h.two := by
  intro t u hu b g E f K R
  obtain ⟨hp,hq⟩ := H R
  exact ⟨R.acquire B hm (save g) hp, R.decide_saved B hq⟩

def archiveFor (G : Grid s n) (M : FiniteMenu.Global n) (h : Large s n) :=
  ∀ (ι : Type) [Fintype ι] (π : Input n ι),
    ∃ (J : Archive G π M h) (k : ℕ),
      Equipped M π h (J.part (duration n) (fun _ => Unit)) (Fin k)

theorem archiveFor.implements (H : archiveFor G M h) (hm : M.Ready) :
    Implements G M h.two := by
  intro ι _ π
  obtain ⟨J,k,hJ⟩ := H ι π
  exact ⟨k,fun _ => Unit,_,hJ.physical hm (fun _ => ())⟩

theorem sufficient_of_archive (D : FiniteMenu.Padding.Size n) (h : D.Large)
    (H : ∀ G : Grid D.scale D.m, archiveFor G (FiniteMenu.Global.forSize D.m) h) :
    Sufficient D := by
  obtain ⟨G⟩ := EpochCounts.grid h.two h.actual
  have hm := FiniteMenu.Global.ready D.m
  exact ⟨G,_,h,(H G).implements hm⟩

end
end SFM.Prior.Control
