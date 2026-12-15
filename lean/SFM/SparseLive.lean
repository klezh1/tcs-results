module
public import SFM.SparseReadings
public import SFM.SparseTrial

/-!
# Measured sparse windows in a live frame

The unnormalized mass is precisely the four-corner difference on
the physical table, with the common prefix and the two exclusive
atom lists. The moving side is the negative-exclusive side. There
is no estimate or change of scale in this identification.
-/

@[expose] public section
namespace SFM.Sparse
open Finset Slab Competitor Widths Interleave LiveProgress PressureAssembly
noncomputable section

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

theorem cover_set (A : ι → Finset α) (u : List ι) :
    cover A u = u.toFinset.biUnion A := by
  ext x
  simp only [Slab.mem_cover_iff, mem_biUnion, List.mem_toFinset]

theorem table_mass (A : ι → Finset α) (f : Finset α → ℝ) (P U V : Finset ι) :
    mass (table A f) P U V = mass f (P.biUnion A) (U.biUnion A) (V.biUnion A) := by
  simp only [mass,table,union_biUnion]

variable [Fintype ι]

def common (q φ : ι → ℝ) (l t : ℝ) :=
  upperSet (q + φ) t ∩ Folds.above (q - φ) l

theorem measured_eq (A : ι → Finset α) (f : Finset α → ℝ)
    (q φ : ι → ℝ) (l t : ℝ) {u v : List ι}
    (hu : u.toFinset = Strip.left q φ l t)
    (hv : v.toFinset = Strip.right q φ l t) :
    Folds.measured (table A f) q φ l t =
      mass f ((common q φ l t).biUnion A) (cover A u) (cover A v) := by
  rw [cover_set,cover_set,hu,hv,← table_mass,mass_comm,Folds.measured,Folds.gap_mass]
  rfl

variable {σ β Ω : Type*} [Fintype α] [Fintype σ] [LinearOrder β]
  {D : Layout α ι σ} {ord : α ↪ β} {t : Slab.Scale ι} (A : Frame D ord t Ω)

def oracle (o : Ω) := table D.A (A.V o).f

theorem oracle_submodular (o : Ω) : IsSubmodular (oracle A o) :=
  table_submodular D.A (A.V o).submodular (partition_of_perm D (.refl _)).separate

namespace Parity.Plan

variable {K m k : ℕ} {R : ℕ → ℝ} {h : ℕ → ℕ} {U : Finset ι} {φ : ℕ → ι → ℝ}
  {ζ δ : ℝ} {P : Plan D.q φ K m h R ζ U δ k}
  (Q : P.Decision A.ν.support (oracle A))

def lower (i : Families K) (j : Rows m) := ((P.strips i j).get (Q.ticket i j)).1
def upper (i : Families K) (j : Rows m) := ((P.strips i j).get (Q.ticket i j)).2

theorem selected (i : Families K) (j : Rows m) :
    Strip D.q (φ i.1) (lower A Q i j) (upper A Q i j) :=
  P.strip i j (List.get_mem _ _)

def windows (i : Families K) : A.Windows (Rows m) where
  pre j := (common D.q (φ i.1) (lower A Q i j) (upper A Q i j)).biUnion D.A
  prob j := Q.prob i j
  nn j := (Q.range i j).1
  mass j o := P.mass i j (oracle A o) (Q.ticket i j)

/-- Both pointwise normalization inequalities of the sparse profile.
The activation probabilities are fixed through the entire fiber. -/
theorem rounding (o : Ω) (ho : o ∈ A.ν.support) (i : Families K) (j : Rows m) :
    P.survey.bill (oracle A o) i j / 2 ≤
      2 * R i.1 * (windows A Q i).prob j * (windows A Q i).mass j o ∧
    2 * R i.1 * (windows A Q i).prob j * (windows A Q i).mass j o ≤
      P.survey.bill (oracle A o) i j :=
  Q.exposure ho (oracle_submodular A o) i j

def moving (i : Families K) (j : Rows m) :=
  Strip.left D.q (φ i.1) (lower A Q i j) (upper A Q i j)

def fixed (i : Families K) (j : Rows m) :=
  Strip.right D.q (φ i.1) (lower A Q i j) (upper A Q i j)

theorem measured (i : Families K) (j : Rows m) (o : Ω) {u v : List ι}
    (hu : u.toFinset = moving A Q i j) (hv : v.toFinset = fixed A Q i j) :
    (windows A Q i).mass j o =
      Interleave.mass (A.V o).f ((windows A Q i).pre j) (cover D.A u) (cover D.A v) :=
  measured_eq D.A (A.V o).f D.q (φ i.1) _ _ hu hv

theorem separate (i : Families K) (j : Rows m) {u v : List ι}
    (hu : u.toFinset = moving A Q i j) (hv : v.toFinset = fixed A Q i j) :
    Disjoint (cover D.A u) (cover D.A v) := by
  refine disjoint_left.mpr ?_
  intro x hx hy
  obtain ⟨s,hs,hxs⟩ := (Slab.mem_cover_iff D.A u x).mp hx
  obtain ⟨t,ht,hxt⟩ := (Slab.mem_cover_iff D.A v x).mp hy
  have he : s = t := by
    by_contra hne
    exact disjoint_left.mp ((partition_of_perm D (.refl _)).separate s t hne) hxs hxt
  subst t
  have hh := List.mem_toFinset.mpr hs
  have hh' := List.mem_toFinset.mpr ht
  rw [hu] at hh
  rw [hv] at hh'
  exact (mem_sdiff.mp hh).2 (mem_sdiff.mp hh').1

theorem masks {γ γ' : Type*} (i : Families K)
    (L : Side α ι (Rows m) γ) (V : Side α ι (Rows m) γ')
    (ha : RestrictionAudit.Anchored L D.leader)
    (hl : ∀ j z, (L.atoms z j).toFinset = moving A Q i j)
    (hr : ∀ j z, (V.atoms z j).toFinset = fixed A Q i j) :
    Masks L V D.leader D.q (φ i.1) (lower A Q i) (upper A Q i) := by
  refine ⟨ha,selected A Q i,?_,?_⟩
  · intro j z t ht
    change t ∈ moving A Q i j
    exact (hl j z) ▸ List.mem_toFinset.mpr ht
  · intro j z t ht
    change t ∈ fixed A Q i j
    exact (hr j z) ▸ List.mem_toFinset.mpr ht

end Parity.Plan
end
end SFM.Sparse
