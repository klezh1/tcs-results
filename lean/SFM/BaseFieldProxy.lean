module

public import SFM.SparsePublicChoice

/-!
# Public upper scores for sparse comparison trials

Only an upper estimate of the true physical score needs to be read.
Its calibration can be verified separately for each oracle table,
as long as the same two affine forms work for all additive offsets.
-/

@[expose] public section
namespace SFM.Sparse.Board.Job
open Finset BaseField FiniteMenu FiniteMenu.Catalogue
open scoped Classical
noncomputable section

variable {ι Y Z V : Type} [Fintype ι] [Fintype Y] [Fintype Z] [DecidableEq V]
    {s : Budget.Scale} {n : ℕ} {u r C : ℝ} {D : ι → ι → ℝ} {q : ι → ℝ}
    {A : ι → Finset V} {pre : Finset V} {L : List ι}
    (J : Job Y Z s n r u C D q A pre L) (d : ℕ) (proj : Finset V → Addr n)
    (G : Global n)

def Proxy (paid : List (Addr n)) (t : Instruction V ι → ℝ) :=
  ∃ z : (Finset V → ℝ) → ℝ,
    Trial.Formula G paid ((d:ℝ)^2) (fun x off => z (fun U => x (proj U)-off)) ∧
    ∀ f, IsSubmodular f → J.T.good f t →
      J.T.M f pre t + J.T.L f t / (d:ℝ)^2 ≤ z f ∧
      z f ≤ Scene.factor J.W (SceneScale.depth n) * J.amount f

def ProxyReceipt (reads : List (Addr n)) :=
  ∀ paid, reads ⊆ paid → ∀ t, (∀ I ∈ J.T.acts, I.physical A proj (t I) ⊆ paid) →
    J.Proxy d proj G paid t

theorem actual [Nonempty Z] {reads : List (Addr n)} (h : J.Receipts proj G reads)
    (hd : 0 < d) (hu : u = r / d) : J.ProxyReceipt d proj G reads := by
  intro paid hp t ht
  exact ⟨fun f => J.T.M f pre t + J.T.L f t / (d:ℝ)^2,
    Trial.of_scene (h.2 paid hp t ht) _,
    fun _ hf hg => ⟨le_rfl,J.price hd hu hf hg⟩⟩

end
end SFM.Sparse.Board.Job
