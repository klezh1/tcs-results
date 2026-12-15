module

public import SFM.InternalPriceCanonical
public import SFM.InternalPriceInstallPool

/-!
# Merging the actual comparison receipts

For a repeated anchor, select one of its funded phases once for every
surviving row. Selection is independent of the insertion at the endpoints.
Receipts from different rounds can be combined after projection onto the
same physical decision problem, including a larger paid history.
-/

@[expose] public section
namespace SFM.InternalPrice.Install
open Finset BaseField FiniteMenu FiniteMenu.Catalogue
open scoped Classical
noncomputable section

variable {n : ℕ} {α ι Ω : Type} [DecidableEq α]
    {A : ι → Finset α} {proj : Finset α → Addr n}
    {a b : List (Instruction α ι)} {l l' : List (Addr n)}
    {S S' : Finset Ω} {f : Ω → Finset α → ℝ}

/-- A receipt is simultaneous on the given set of rows. -/
def Funded (A : ι → Finset α) (proj : Finset α → Addr n) (a : List (Instruction α ι))
    (l : List (Addr n)) (S : Finset Ω) (f : Ω → Finset α → ℝ) : Prop :=
  ∃ W : Lookup A proj a l, ∀ o ∈ S, ∀ I : Instruction α ι, I.anchor ∈ a →
    I.cost A (f o) (W.phase I) ≤ I.target A (f o)

namespace Funded

theorem restrict (h : Funded A proj a l S f) (ha : b ⊆ a) (hl : l ⊆ l') (hs : S' ⊆ S) :
    Funded A proj b l' S' f := by
  obtain ⟨W,hw⟩ := h
  exact ⟨⟨W.phase,fun I hI => W.legal I (ha hI),
    fun I hI => fun _ hx => hl (W.paid I (ha hI) hx)⟩,
    fun o ho I hI => hw o (hs ho) I (ha hI)⟩

theorem merge {K : Type} {a : K → List (Instruction α ι)}
    (h : ∀ k, Funded A proj (a k) l S f)
    (hc : ∀ I : Instruction α ι, I.anchor ∈ b → ∃ k, I.anchor ∈ a k) :
    Funded A proj b l S f := by
  choose W hw using h
  let key := fun (I : Instruction α ι) (hI : I.anchor ∈ b) => (hc I hI).choose
  have hk (I : Instruction α ι) (hI : I.anchor ∈ b) : I.anchor ∈ a (key I hI) :=
    (hc I hI).choose_spec
  let t := fun I : Instruction α ι =>
    if hI : I.anchor ∈ b then (W (key I hI)).phase I else 0
  have ht (I : Instruction α ι) (hI : I.anchor ∈ b) :
      t I = (W (key I hI)).phase I := dite_eq_left hI
  have he (I : Instruction α ι) (hI : I.anchor ∈ b) : I.phase (t I) := by
    rw [ht I hI]
    exact (W _).legal I (hk I hI)
  have hp (I : Instruction α ι) (hI : I.anchor ∈ b) : I.physical A proj (t I) ⊆ l := by
    rw [ht I hI]
    exact (W _).paid I (hk I hI)
  refine ⟨⟨t,he,hp⟩,?_⟩
  intro o ho I hI
  change I.cost A (f o) (t I) ≤ I.target A (f o)
  rw [ht I hI]
  exact hw _ o ho I (hk I hI)

theorem combine (ha : Funded A proj a l S f) (hb : Funded A proj b l S f) :
    Funded A proj (a ++ b) l S f := by
  apply merge (a := fun k : Bool => if k then a else b)
  · intro k
    cases k
    · exact hb
    · exact ha
  · intro I hI
    exact (List.mem_append.mp hI).elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩)

theorem pooled {K : Type} [Fintype K] {a : K → List (Instruction α ι)} :
    Funded A proj (pool a) l S f ↔ ∀ k, Funded A proj (a k) l S f :=
  ⟨fun h k => h.restrict (sublist a k).subset (List.Subset.refl _) (Subset.refl _),
    fun h => merge h fun _ hI => (member _).mp hI⟩

end Funded
end
end SFM.InternalPrice.Install
