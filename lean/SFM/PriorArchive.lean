module

public import SFM.PriorSupply
public import SFM.LiveProgressArchive
public import SFM.PriorFrozenStation

/-!
# Reading the archive at a free station

A comparison record is used only after the last pilot has closed. At
that point the sparse comparison chooses the actual normalization.
We then check all signs and perform the progress test with that
normalization. At installation there is no need for a progress test.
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

namespace Archive
variable (J : Archive G π M h)

def usableAt (R : Station L M π hn t u hu b E f K) : Prop :=
  (J.part T C).paid u b E f →
  (¬ Refresh.active π b u.data.past.time (u.rows hu) E f →
    (front T G C π h).paid u b E R.nextFile → (J.part T C).paid u b E R.nextFile) ∧
  (Refresh.active π b u.data.past.time (u.rows hu) E f →
    ∀ l, R.Purchase (front T G C π h) (3/16) l → R.Supplement (J.part T C) l)

def Maintained :=
  ∀ {T C t u hu b} {g : Ground n} {E : Epoch g ι} {f : File s G ι C g} {K}
      {L : Inventory T G ι C} (R : Station L M π h.two t u hu b E f K), J.usableAt R

theorem equip (hm : M.Ready)
    (hd : FiniteMenu.Listed M.numbers (Sparse.SceneScale.floor s)⁻¹)
    (hl : ∀ i : ℤ, -2^64 ≤ i → i ≤ 2^64 → FiniteMenu.Listed M.numbers (s.p i))
    (H : J.Maintained) (B : Type) [Fintype B] :
    Equipped M π h (J.part T C) B := by
  intro t u hu b g E f K R
  refine ⟨fun _ ha => (H R ha).2,?_⟩
  intro ha hz hf hp
  have hj := (H R ha).1 hz hf
  exact ⟨hj,R.from_archive h B hm hd hl hf hp J hj⟩

end Archive

theorem sufficient_of_maintenance (D : FiniteMenu.Padding.Size n) (hd : D.Large)
    (H : ∀ (G : Grid D.scale D.m) (ι : Type) [Fintype ι] (π : Input D.m ι),
      ∃ J : Archive G π (FiniteMenu.Global.forSize D.m) hd, J.Maintained) :
    Sufficient D := by
  apply sufficient_of_archive D hd
  intro G ι _ π
  obtain ⟨hm,hf,hl⟩ := FiniteMenu.Global.ready_at D
  obtain ⟨J,hJ⟩ := H G ι π
  exact ⟨J,1,J.equip hm hf hl hJ (Fin 1)⟩

end
end SFM.Prior.Control
