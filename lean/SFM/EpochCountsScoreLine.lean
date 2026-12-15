module

public import SFM.EpochCountsQueries
public import SFM.EpochCountsVector
public import SFM.InternalPriceInstallLookup

/-!
# A row score from an installed list of pilot instructions

A row uses no unrecorded value at inactive trials. Active trials
charge only the new deterministic invoice, with the anchored pilot
addresses supplied by the current public lookup.
-/

@[expose] public section
namespace SFM.Sparse.Parity.Plan
open Finset BaseField Board FiniteMenu FiniteMenu.Catalogue
open scoped Classical
noncomputable section

variable {ι Y Z V : Type} [Fintype ι] [DecidableEq ι] [Fintype Y] [Fintype Z] [Nonempty Z]
  [DecidableEq V] {K M b : ℕ} {q : ι → ℝ} {R : ℕ → ℝ} {h : ℕ → ℕ}
  {U : Finset ι} {φ : ℕ → ι → ℝ} {ζ ε : ℝ}
  (P : Plan q φ K M h R ζ U ε b) (i : Families K) (w : Rows M)
  {s : Budget.Scale} {n m N : ℕ} {D : ι → ι → ℝ} {a δ u C : ℝ}
  {y : Y → ι → ℝ} {z : Z → ι → ℝ} {A : ι → Finset V} {L : List ι}
  (B : Prepared s n m N a δ u (R i.1) C D q y z)
  (H : Reference n A q L) (d : ℕ) (t : Instruction V ι → ℝ)
  (proj : Finset V → Addr n) (G : Global n) {r v : ℕ}
  (x : Fin r → P.Ticket i w × Fin m) (old : Fin v → Fin m) (enabled : Fin r → Prop)
  {paid : List (Addr n)}
open InformationCost InternalPrice Repair

theorem score_reads (x : P.Ticket i w × Fin m) (k : Fin m)
    (hp : Large s n) {e : ℕ} (hd : Dyadic.Good s e)
    (he : ζ = Dyadic.unit e) (hr : R i.1 ≤ 8)
    (hm : let J := P.program i w B H x.1 x.2 k
      J.S.positions (Parity.selected (R i.1) i.2 w q L) * (J.S.keys.length+1) ≤ G.bound)
    {pool : List (Instruction V ι)} (hs : Schedule.Fits pool G)
    (hsub : (P.program i w B H x.1 x.2 k).T.acts.Sublist pool) :
    ∃ reads, (P.program i w B H x.1 x.2 k).Receipts proj G reads := by
  have hb := P.deck.bands _ i.1.isLt
  rw [he] at hb
  exact Job.receipt _ proj G hp hd hb.positions hb.period hr hm (hs.portion hsub)

theorem score_lookup {pool : List (Instruction V ι)} (W : Install.Lookup A proj pool paid)
    (ha : Listed G.numbers ((d:ℝ)^2))
    (hm : ∀ j, enabled j → ∀ k,
      let J := P.program i w B H (x j).1 (x j).2 (old k)
      J.T.acts ⊆ pool ∧ ∃ reads, J.Receipts proj G reads ∧ reads ⊆ paid) :
    ∃ p : Trial.Scores G.aggregate G.numbers (r*v), ∀ j, enabled j → ∀ k,
      let e := Phase.index j k
      (p.M e).Supported paid ∧ (p.L e).Supported paid ∧
        ∀ f off, (p.M e).eval f + (p.L e).eval f / (p.a e : ℝ) =
          P.score i w B H d W.phase (fun U => f (proj U)-off) (x j) (old k) := by
  apply P.score_vector i w B H d W.phase proj G x old enabled ha
  intro j hj k
  obtain ⟨hs,l,h,hp⟩ := hm j hj k
  apply h.2 paid hp W.phase
  intro I hi
  obtain ⟨J,hJ,rfl⟩ := List.mem_map.mp hi
  exact W.paid J.anchor (by rw [J.anchor_anchor]; exact hs (List.mem_map_of_mem hJ))

end
end SFM.Sparse.Parity.Plan
