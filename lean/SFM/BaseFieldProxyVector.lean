module

public import SFM.BaseFieldProxy

/-!
# A common vector of sparse row estimates
-/

@[expose] public section
namespace SFM.Sparse.Parity.Plan
open Finset BaseField Board FiniteMenu FiniteMenu.Catalogue InternalPrice
open scoped Classical
noncomputable section

variable {ι Y Z V : Type} [Fintype ι] [DecidableEq ι] [Fintype Y] [Fintype Z] [Nonempty Z]
  [DecidableEq V] {K M b : ℕ} {q : ι → ℝ} {R : ℕ → ℝ} {h : ℕ → ℕ}
  {U : Finset ι} {φ : ℕ → ι → ℝ} {ζ ε : ℝ}
  (P : Plan q φ K M h R ζ U ε b) (i : Families K) (w : Rows M)
  {s : Budget.Scale} {n m N : ℕ} {D : ι → ι → ℝ} {a δ u C : ℝ}
  {y : Y → ι → ℝ} {z : Z → ι → ℝ} {A : ι → Finset V} {L : List ι}
  (B : Prepared s n m N a δ u (R i.1) C D q y z)
  (H : Reference n A q L) (d : ℕ)
  (proj : Finset V → Addr n) (G : Global n) {r v : ℕ}
  (x : Fin r → P.Ticket i w × Fin m) (old : Fin v → Fin m)
  {paid : List (Addr n)} {pool : List (Instruction V ι)}

theorem proxy_vector (W : Install.Lookup A proj pool paid)
    (ha : Listed G.numbers ((d:ℝ)^2))
    (hm : ∀ j k,
      let J := P.program i w B H (x j).1 (x j).2 (old k)
      J.T.acts ⊆ pool ∧ ∃ reads, J.ProxyReceipt d proj G reads ∧ reads ⊆ paid) :
    ∃ p : Trial.Scores G.aggregate G.numbers (r*v), ∀ j k,
      let e := Phase.index j k
      let J := P.program i w B H (x j).1 (x j).2 (old k)
      (p.M e).Supported paid ∧ (p.L e).Supported paid ∧
        ∀ (f : Addr n → ℝ) (off : ℝ), let g := fun U => f (proj U)-off
          IsSubmodular g → J.T.good g W.phase →
          let a := (p.M e).eval f + (p.L e).eval f / (p.a e : ℝ)
          P.score i w B H d W.phase g (x j) (old k) ≤ a ∧
          a ≤ Scene.factor J.W (SceneScale.depth n)*J.amount g := by
  have hx (j : Fin r) (k : Fin v) :
      (P.program i w B H (x j).1 (x j).2 (old k)).Proxy d proj G paid W.phase := by
    obtain ⟨hs,l,h,hp⟩ := hm j k
    apply h paid hp W.phase
    intro I hi
    obtain ⟨J,hJ,rfl⟩ := List.mem_map.mp hi
    exact W.paid J.anchor (by rw [J.anchor_anchor]; exact hs (List.mem_map_of_mem hJ))
  unfold Job.Proxy at hx
  choose z hz hcal using hx
  let amount := fun (e : Fin (r*v)) (f : Addr n → ℝ) (off : ℝ) =>
    z (finProdFinEquiv.symm e).1 (finProdFinEquiv.symm e).2 (fun U => f (proj U)-off)
  obtain ⟨p,hp⟩ := Trial.bundle (fun _ => True) amount ha
    (fun _ _ => hz _ _)
  refine ⟨p,fun j k => ?_⟩
  obtain ⟨hM,hL,he⟩ := hp (Phase.index j k) trivial
  refine ⟨hM,hL,?_⟩
  intro f off g hf hg
  have hv := he f off
  simp only [amount,Phase.index,Equiv.symm_apply_apply] at hv
  exact ⟨(hcal j k g hf hg).1.trans hv.ge,hv.le.trans (hcal j k g hf hg).2⟩

end
end SFM.Sparse.Parity.Plan
