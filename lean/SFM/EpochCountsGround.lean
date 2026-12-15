module
public import SFM.EpochCountsRosterInstall
public import SFM.RestrictionAuditGround

/-!
# The ground set after permanent identifications

The roster at a new epoch consists of precisely the original identities
of the remaining free labels. A successful permanent operation drops one
of those identities forever, whether it fixes a label or identifies it
with another free label.
-/

@[expose] public section
namespace SFM.EpochCounts
open Finset Movement Resample Information Ticks Ticks.History Budget CenterUpdate RestrictionAudit
open scoped Classical
noncomputable section

namespace Ground
variable {n : ℕ} (g : RestrictionAudit.Ground n)

def embedding : Index g.size ↪ Index n := ⟨g.origin,g.origin_injective⟩

def free (n : ℕ) : Finset (Index n) :=
  univ.filter fun i => i ≠ .inl false ∧ i ≠ .inl true

def active := (free g.size).map (embedding g)

def retired := (univ.image g.rep)ᶜ

theorem free_iff (i : Index n) : i ∈ free n ↔ ∃ j, i = .inr j := by
  rcases i with (b|j)
  · cases b <;> simp [free]
  · simp [free]

theorem active_iff (i : Index n) :
    i ∈ active g ↔ ∃ j, i = .inr (g.rep j) := by
  constructor
  · intro h
    obtain ⟨x,hx,he⟩ := mem_map.mp h
    obtain ⟨j,rfl⟩ := (free_iff _).mp hx
    exact ⟨j,he.symm⟩
  · rintro ⟨j,rfl⟩
    exact mem_map.mpr ⟨.inr j,(free_iff _).mpr ⟨j,rfl⟩,rfl⟩

theorem fixed (b : Bool) : Sum.inl b ∉ active g := by
  simp [active_iff]

theorem retired_refine (h : RestrictionAudit.Ground g.size) :
    retired g ⊆ retired (g.refine h) := by
  apply compl_subset_compl.mpr
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact mem_image.mpr ⟨h.rep j,mem_univ _,rfl⟩

theorem retired_next (m : RestrictionAudit.Ground.Move g) :
    retired g ⊆ retired m.next := by
  apply compl_subset_compl.mpr
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact mem_image.mpr ⟨(m.numbering.symm j).val,mem_univ _,rfl⟩

theorem retired_new (m : RestrictionAudit.Ground.Move g) :
    g.rep m.remove ∉ retired g ∧ g.rep m.remove ∈ retired m.next := by
  refine ⟨fun h => (mem_compl.mp h) (mem_image.mpr ⟨m.remove,mem_univ _,rfl⟩),
    mem_compl.mpr ?_⟩
  intro h
  obtain ⟨j,_,hj⟩ := mem_image.mp h
  exact (m.numbering.symm j).property (g.rep_injective hj)

variable {Ω E T : Type*} [Fintype Ω] {H : History Ω T} {N : ℕ} {a : Ω}
  {U : Schedule H (Index n) E N} {X : Index n → Ω → Bool}
  (hx : ∀ b x, X (.inl b) x = b) (e : E)
  (hm : active g = U.active e a) (hn : ∀ f, Sum.inl false ∉ U.active f a)

def roster : Roster U X e a (Index g.size) where
  label := embedding g
  lo := .inl false
  hi := .inl true
  low := hx false
  high := hx true
  excluded := hn
  free := free g.size
  included i h₁ h₂ := mem_filter.mpr ⟨mem_univ i,h₁,h₂⟩
  active := hm

theorem separated (ha : 0 < H.μ.p a) (s : Scale)
    (h : g.Separated (H.frame X ((U.born e).time a) a).d (s.p (-32000032))) :
    (roster g hx e hm hn).Separated ha s := by
  intro i j hij
  have hh := h i j hij
  rw [U.birth_d X] at hh
  exact hh

theorem card (n : ℕ) : Fintype.card (Index n) = n+2 := by
  simp [Index,add_comm]

end Ground
end
end SFM.EpochCounts
