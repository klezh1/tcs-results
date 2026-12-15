module

public import SFM.MeasuredSampleAtlasStamp

/-!
# A single reusable history for each accepted bank stamp

All paid histories admitting a stamp contain the addresses supporting
the decoded affine records, their offsets, and the fixed correction
reads. Consequently the next policy can be chosen using only the
stamp and the already announced address batch. It does not depend on
the particular order in which the first policy read the table.
-/

@[expose] public section
namespace SFM.MeasuredSample

open Finset FiniteMenu
open scoped Classical
noncomputable section

variable {α β : Type} [Fintype α] [Fintype β]
    {φ : Finset β → Finset α} {o : Option (Finset α)} {c : Record β}
    {h : History α} {E : History α → Prop}

def footprint (E : History α → Prop) :=
  (univ.filter fun x => ∀ h, E h → x ∈ h).toList

theorem mem_footprint {x : Finset α} : x ∈ footprint E ↔ ∀ h, E h → x ∈ h := by
  simp [footprint]

theorem footprint_le (he : E h) : footprint E ⊆ h :=
  fun _ hx => mem_footprint.mp hx h he

theorem Ready.footprint (hr : ∀ h, E h → Ready φ o h c) :
    Ready φ o (MeasuredSample.footprint E) c := by
  let t := (univ.filter (fun x => c.coeff x ≠ 0)).toList
  have hs (x : Finset β) : x ∈ t ↔ c.coeff x ≠ 0 := by simp [t]
  refine ⟨t, ⟨?_,?_⟩,?_⟩
  · intro x hx
    apply mem_footprint.mpr
    intro l he
    obtain ⟨k,hk,hc⟩ := hr l he
    exact hk.1 x (by_contra fun hn => (hs x).mp hx (hc x hn))
  · intro x hx
    by_contra hn
    apply hx
    apply mem_footprint.mpr
    intro l he
    obtain ⟨k,hk,_⟩ := hr l he
    exact by_contra fun h => hn (hk.2 x h)
  · intro x hx
    exact not_not.mp (fun hn => hx ((hs x).mpr hn))

namespace Mesh.Bin

variable [DecidableEq α] [DecidableEq β] {γ δ : Type} [LinearOrder γ]
    {p : Bin α β γ δ} {a : Records β} {L R k : ℕ}

theorem Stocked.footprint (he : E h) (hr : ∀ l, E l → p.Stocked L R k l a) :
    p.Stocked L R k (MeasuredSample.footprint E) a := by
  refine ⟨?_, (hr h he).2⟩
  intro d hd
  refine ⟨⟨Ready.footprint (fun l hl => ((hr l hl).1 d hd).1.record),?_⟩,
    ((hr h he).1 d hd).2⟩
  exact fun _ hx => mem_footprint.mpr fun l hl => ((hr l hl).1 d hd).1.reads hx

end Mesh.Bin
end
end SFM.MeasuredSample

namespace SFM.PriceTransport.Model

open Finset MeasuredSample RestrictionAudit
open scoped Classical
noncomputable section

variable {α β γ ι Z : Type} [Fintype α] [Fintype β] [Fintype ι] [Fintype Z]
    [DecidableEq α] [DecidableEq β] [DecidableEq ι] [LinearOrder γ]
    {A : Model α β γ ι Z} {N L R k H : ℕ} {h : History β}
    {a : A.Bank N} {E : History β → Prop} {s : Setup.Stamp β}

theorem Banked.footprint (he : E h) (hr : ∀ l, E l → A.Banked N L R k l a) :
    A.Banked N L R k (MeasuredSample.footprint E) a :=
  fun i x => MeasuredSample.Mesh.Bin.Stocked.footprint he (fun l hl => hr l hl i x)

def commonHistory (A : Model α β γ ι Z) (N L R k H : ℕ) (s : Setup.Stamp β) :=
  (A.initialBook N).toList ++
    footprint (fun h => Setup.accept (A.bankImage N L R k H) h s)

theorem common_initial (A : Model α β γ ι Z) (N L R k H : ℕ) (s : Setup.Stamp β) :
    A.initialBook N ⊆ (A.commonHistory N L R k H s).toFinset := by
  intro x hx
  exact List.mem_toFinset.mpr (List.mem_append.mpr (Or.inl (by simpa using hx)))

theorem common_le (hp : A.initialBook N ⊆ h.toFinset)
    (hs : Setup.accept (A.bankImage N L R k H) h s) :
    A.commonHistory N L R k H s ⊆ h := by
  intro x hx
  rcases List.mem_append.mp hx with hx|hx
  · exact List.mem_toFinset.mp (hp (by simpa using hx))
  exact footprint_le (E := fun h => Setup.accept (A.bankImage N L R k H) h s) hs hx

theorem common_banked (hs : Setup.accept (A.bankImage N L R k H) h s) :
    A.Banked N L R k (A.commonHistory N L R k H s) (A.bankRecord N L R k s) := by
  have ha := Banked.footprint (A := A) (E := fun h => Setup.accept (A.bankImage N L R k H) h s)
    hs (fun _ hl => (A.bankRecord_ok hl).1)
  exact ha.mono (fun _ hx => List.mem_append.mpr (Or.inr hx))

end
end SFM.PriceTransport.Model
