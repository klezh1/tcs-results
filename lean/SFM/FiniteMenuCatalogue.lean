module

public import SFM.FiniteMenuUniversal

/-!
# Dependent finite catalogues and transport to canonical ground sets

The index type and even its family of sign and coin types may depend on
a public discrete setting. Local ground sets are transported to Fin m
before their lists are compared. No arbitrary real coefficient can enter
this construction, since all catalogue entries are Kernels.Form values.
-/

@[expose] public section
namespace SFM.FiniteMenu

open Finset Kernels
open scoped Classical
noncomputable section

variable {P R Q I J : Type}

theorem forms_eq (F : Finset (Form Q)) : forms (menu F) = F := by
  ext a
  constructor
  · intro ha
    rcases mem_union.mp ha with ha | ha
    · rcases mem_union.mp ha with ha | ha
      · obtain ⟨i,_,rfl⟩ := mem_image.mp ha
        exact i.property
      · obtain ⟨j,_,rfl⟩ := mem_image.mp ha
        exact j.1.property
    · obtain ⟨j,_,rfl⟩ := mem_image.mp ha
      exact j.2.property
  · intro ha
    exact mem_union_left _ (mem_union_left _ (mem_listForms (menu F).form ⟨a,ha⟩))

theorem projected_of_forms [Fintype P] [Fintype Q] {F : Finset (Form P)}
    {G : Finset (Form Q)} (hf : projections Q F ⊆ G) (φ : P → Q) (o : Option Q) :
    Projected (menu F) φ o G :=
  Projected.of_subset _ _ _ (by rw [forms_eq]; exact hf)

theorem projections_mono [Fintype P] [Fintype Q] {F G : Finset (Form P)} (hf : F ⊆ G) :
    projections Q F ⊆ projections Q G := by
  intro a ha
  obtain ⟨⟨φ,o,b⟩, _,rfl⟩ := mem_image.mp ha
  exact project_mem (hf b.property) φ o

namespace Catalogue

abbrev Addr (n : ℕ) := Finset (Fin n)
abbrev Forms (n : ℕ) := Finset (Form (Addr n))
abbrev Minors (n : ℕ) := (k : Fin (n+1)) → Forms k.val

/-- The finite list of all real-table-independent tests of each discrete
setting, with dependent internal control types. -/
def collect {A : Type*} [Fintype A] {I J : A → Type} [∀ t, Fintype (I t)]
    [∀ t, Fintype (J t)] (M : ∀ t, Menu Q (I t) (J t)) : Finset (Form Q) :=
  univ.biUnion fun t => forms (M t)

theorem collect_subset {A : Type*} [Fintype A] {I J : A → Type} [∀ t, Fintype (I t)]
    [∀ t, Fintype (J t)] (M : ∀ t, Menu Q (I t) (J t)) (t : A) :
    forms (M t) ⊆ collect M :=
  fun _ ha => mem_biUnion.mpr ⟨t,mem_univ t,ha⟩

/-- A finite family indexed on a possibly different finite parameter type
at each local dimension. -/
def collectLocal {n : ℕ} {A : Fin (n+1) → Type*} [∀ k, Fintype (A k)]
    {I J : (k : Fin (n+1)) → A k → Type} [∀ k i, Fintype (I k i)] [∀ k i, Fintype (J k i)]
    (M : ∀ k i, Menu (Addr k.val) (I k i) (J k i)) : Minors n :=
  fun k => collect (M k)

def gather {n : ℕ} (L : Minors n) : Forms n :=
  univ.biUnion fun k => projections (Addr n) (L k)

theorem gather_subset {n : ℕ} (L : Minors n) (k : Fin (n+1)) :
    projections (Addr n) (L k) ⊆ gather L :=
  fun _ ha => mem_biUnion.mpr ⟨k,mem_univ k,ha⟩

def relabel (e : P ≃ R) (a : Form P) : Form R :=
  ⟨a.constant, a.coeff ∘ e.symm⟩

theorem relabel_project [Fintype P] [Fintype R] (e : P ≃ R) (φ : P → Q)
    (o : Option Q) (a : Form P) :
    project (φ ∘ e.symm) o (relabel e a) = project φ o a := by
  have hp : push (φ ∘ e.symm) (relabel e a) = push φ a := by
    apply form_ext
    · rfl
    intro q
    exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  have hc : ∑ r, (relabel e a).coeff r = ∑ p, a.coeff p :=
    Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  rw [project, project, hp, hc]

def transport (e : P ≃ R) (F : Finset (Form P)) : Finset (Form R) := F.image (relabel e)

theorem transport_subset [Fintype P] [Fintype R] [Fintype Q]
    (e : P ≃ R) {F : Finset (Form P)} {G : Finset (Form R)} (he : transport e F ⊆ G) :
    projections Q F ⊆ projections Q G := by
  intro a ha
  obtain ⟨⟨φ,o,b⟩,_,rfl⟩ := mem_image.mp ha
  rw [← relabel_project e φ o b.val]
  exact project_mem (he (mem_image_of_mem _ b.property)) _ _

def sizeIndex {β : Type} [Fintype β] {n : ℕ} (hn : Fintype.card β ≤ n) : Fin (n+1) :=
  ⟨Fintype.card β, Nat.lt_succ_of_le hn⟩

def canonical (β : Type) [Fintype β] : Finset β ≃ Addr (Fintype.card β) :=
  (Fintype.equivFin β).finsetCongr

theorem arbitrary {n : ℕ} {β : Type} [Fintype β] [Fintype I] [Fintype J]
    (L : Minors n) (hn : Fintype.card β ≤ n) (M : Menu (Finset β) I J)
    (he : transport (canonical β) (forms M) ⊆ L (sizeIndex hn)) {F : Forms n}
    (hg : gather L ⊆ F) (φ : Finset β → Addr n) (o : Option (Addr n)) :
    Projected M φ o F :=
  Projected.of_subset _ _ _
    ((transport_subset _ he).trans ((gather_subset L _).trans hg))

/-- An arbitrary relabelling preserves submodularity. Consequently a local
plan can be instantiated directly on the canonical copy as well. -/
theorem relabel_submodular {α β : Type} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) {f : Finset α → ℝ} (hf : IsSubmodular f) :
    IsSubmodular (f ∘ e.symm.finsetCongr) := by
  intro A B
  simp only [Function.comp_apply, Equiv.finsetCongr_apply, map_union, map_inter]
  exact hf _ _

end Catalogue
end
end SFM.FiniteMenu
