module

public import SFM.RepairBinApply
public import SFM.RepairBinCatalogue

/-!
# Canonical local indexing for bins of changing size

Choose the numbering from the set of birth representatives, never from
the ambient quotient. This works for empty bins and for the bins on
the two endpoints as well. A clean chart has the same numbering even
if the carrier of the entire live quotient has changed.
-/

@[expose] public section
namespace SFM.Repair

open Finset Phases Phases.Scores MeasuredSample Mesh
open scoped Classical
noncomputable section

structure Front (α Ω Z : Type) where
  birth : Scores α (Signs Z)
  active : Scores Ω (Signs Z)
  T : ℕ
  o : α → Option Ω
  u : Ω ↪ α
  g : α → α
  collapse : birth.Collapse active T o
  selected : ∀ i, o (u i) = some i
  rep : ∀ a i, o a = some i → g a = u i
  balanced : birth.Balanced
  actual : active.Balanced
  mono : Monotone active.plain

namespace Front

variable {α Ω Z : Type} [Fintype Ω] (c : Front α Ω Z)

def atoms (θ : ℝ) (b : ℕ) :=
  (univ.filter fun i => c.active.raw .bin θ i = b).map c.u

theorem mem_atoms (θ : ℝ) (b : ℕ) (a : α) :
    a ∈ c.atoms θ b ↔ ∃ i, c.active.raw .bin θ i = b ∧ c.u i = a := by
  simp [atoms]

theorem occupied (θ : ℝ) (b : ℕ) :
    (c.atoms θ b).Nonempty ↔ b ∈ univ.image (c.active.raw .bin θ) := by
  simp only [Finset.Nonempty,mem_atoms,mem_image,mem_univ,true_and]
  exact ⟨fun ⟨_,i,h,_⟩ => ⟨i,h⟩,fun ⟨i,h⟩ => ⟨_,i,h,rfl⟩⟩

def enumerate (A : Finset α) : Fin A.card ↪ α :=
  A.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

theorem enumerate_mem (A : Finset α) (i : Fin A.card) : enumerate A i ∈ A :=
  (A.equivFin.symm i).property

theorem enumerate_all (A : Finset α) (a : α) (ha : a ∈ A) : ∃ i, enumerate A i = a := by
  refine ⟨A.equivFin ⟨a,ha⟩,?_⟩
  exact congrArg Subtype.val (A.equivFin.symm_apply_apply ⟨a,ha⟩)

theorem active_enumeration (θ : ℝ) (b : ℕ) :
    ∃ e : Fin (c.atoms θ b).card ↪ Ω,
      c.active.InBin θ e b ∧ e.trans c.u = enumerate (c.atoms θ b) := by
  let A := c.atoms θ b
  have h (i : Fin A.card) : ∃ j, c.active.raw .bin θ j = b ∧ c.u j = enumerate A i :=
    (c.mem_atoms θ b _).mp (enumerate_mem _ _)
  choose v hv hw using h
  have hi : Function.Injective v := fun i j he =>
    (enumerate A).injective ((hw i).symm.trans ((congrArg c.u he).trans (hw j)))
  refine ⟨⟨v,hi⟩, ?_, Function.Embedding.ext hw⟩
  intro j
  constructor
  · rintro ⟨i,rfl⟩
    exact hv _
  · intro hj
    obtain ⟨i,he⟩ := enumerate_all A (c.u j) ((c.mem_atoms θ b _).mpr ⟨j,hj,rfl⟩)
    exact ⟨i,c.u.injective ((hw i).trans he)⟩

def labels (θ : ℝ) (b : ℕ) := (c.active_enumeration θ b).choose

theorem in_bin (θ : ℝ) (b : ℕ) : c.active.InBin θ (c.labels θ b) b :=
  (c.active_enumeration θ b).choose_spec.1

theorem wired (θ : ℝ) (b : ℕ) :
    (c.labels θ b).trans c.u = enumerate (c.atoms θ b) :=
  (c.active_enumeration θ b).choose_spec.2

theorem size_le (θ : ℝ) (b : ℕ) : (c.atoms θ b).card ≤ Fintype.card Ω :=
  by simpa using Fintype.card_le_of_injective _ (c.labels θ b).injective

def Interior (θ : ℝ) (b : ℕ) :=
  0 ≤ θ ∧ θ ≤ 1 ∧ c.birth.rawAt .bin θ 0 < b ∧ b < c.birth.rawAt .bin θ c.T

def chart {θ : ℝ} {b : ℕ} (h : c.Interior θ b) :
    Chart α Ω (Fin (c.atoms θ b).card) Z :=
  ⟨c.birth,c.active,c.T,θ,b,c.o,c.u,c.g,c.labels θ b,c.collapse,c.selected,c.rep,
    c.in_bin θ b,h.1,h.2.1,h.2.2.1,h.2.2.2,c.balanced,c.actual⟩

theorem wire_chart {θ : ℝ} {b : ℕ} (h : c.Interior θ b) :
    (c.chart h).wire = enumerate (c.atoms θ b) := c.wired _ _

end Front
end
end SFM.Repair
