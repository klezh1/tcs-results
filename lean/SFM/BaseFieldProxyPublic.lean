module

public import SFM.BaseFieldProxyWinner
public import SFM.BaseFieldProxyVector

/-!
# Public selection using paid proxy forms

A single indexed pair is optimal in the proxy readings for every
retained world at this node. This suffices for a simultaneous bound
on the true physical costs, including the zero-mass branch.
-/

@[expose] public section
namespace SFM.Sparse.Parity.Plan
open Finset BaseField Board SlabSlack Kernels LiveProgress InternalPrice
open FiniteMenu FiniteMenu.Catalogue FiniteMenu.Parameters
open scoped Classical
noncomputable section

variable {ι Y Z V Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Y] [Fintype Z]
  [Nonempty Z] [DecidableEq V] {K M b : ℕ} {q : ι → ℝ} {R : ℕ → ℝ} {h : ℕ → ℕ}
  {U : Finset ι} {φ : ℕ → ι → ℝ} {ζ ε : ℝ}
  (P : Plan q φ K M h R ζ U ε b) (i : Families K) (w : Rows M)
  {s : Budget.Scale} {n m N : ℕ} {D : ι → ι → ℝ} {a δ u C : ℝ}
  {y : Y → ι → ℝ} {z : Z → ι → ℝ} {A : ι → Finset V} {L : List ι}
  (B : Prepared s n m N a δ u (R i.1) C D q y z)
  (H : Reference n A q L) (d : ℕ)
  {ν : Law (Fin m)} {G : Global n} {proj : Finset V → Addr n}
  {l paid : List (Addr n)} {pool : List (Instruction V ι)}
  (E : P.Election i w ν G (fun x => proj (x.biUnion A)) l)
  (code : Fin G.letters) (old : Fin (repeats n) → Fin m)
  (W : Install.Lookup A proj pool paid)
  {μ : Law Ω} {x : Ω → Addr n → ℝ} {f : Ω → Finset V → ℝ}
  (v : Reply μ x G.target paid)

def ProxyReady :=
  ∀ (j k : Fin (repeats n)), let a := E.draw.codes.decode code j
    let J := P.program i w B H a.1 a.2 (old k)
    J.T.acts ⊆ pool ∧ ∃ reads, J.ProxyReceipt d proj G reads ∧ reads ⊆ paid

include v in
theorem proxy_public (hn : 0 < n) (hl : l ⊆ paid)
    (hf : ∀ o, IsSubmodular (f o))
    (tr : ∀ o ∈ μ.support, ∃ off, f o = (fun U => x o (proj U)-off))
    (valid : ∀ o ∈ μ.support, E.Valid (Competitor.table_submodular A (hf o) H.disjoint))
    {c : ℝ} (hc : 0 ≤ c)
    (rate : ∀ (b : P.Ticket i w × Fin m) k, 16 * Slots.mult (Fields ι Y Z) *
      Scene.factor (P.program i w B H b.1 b.2 k).W (SceneScale.depth n) ≤ c)
    (ha : Listed G.numbers ((d:ℝ)^2))
    (ready : P.ProxyReady i w B H d E code old (pool:=pool) (paid:=paid))
    (good : ∀ o ∈ μ.support, P.Accurate i w B H E code old W.phase (f o))
    (hit : ∀ o ∈ μ.support, ∀ hp : 0 < P.survey.bill (Competitor.table A (f o)) i w,
      Phase.Hit E.draw (P.fresh i w ν (Competitor.table_submodular A (hf o) H.disjoint) hp)
        (fun e => P.profileValue i w s y z N a δ u (Competitor.table A (f o))
          (greedyBase A (R i.1) i.2 w q L (f o)) (old e))
        (6 * budget (R i.1) i.2 w q (Competitor.table A (f o)) y z)
        (cutoff (h i.1)) code) :
    ∃ j k, let a := E.draw.codes.decode code j
      ∀ o ∈ μ.support, P.acceptable i w (Competitor.table A (f o)) a.1 ∧
        (¬ (∀ u ∈ μ.support, P.survey.bill (Competitor.table A (f u)) i w = 0) →
          P.offer i w B H d W.phase (f o) a (old k) ≤
            (12*c) * budget (R i.1) i.2 w q (Competitor.table A (f o)) y z) := by
  by_cases he : E.active = true
  · obtain ⟨p,hp⟩ := P.proxy_vector i w B H d proj G (E.draw.codes.decode code)
      old W ha ready
    let pick := (E.setup he).pick (Phase.spread (repeats n) (E.draw.codes.decode code))
      paid p v.signs
    have hwin (o : Ω) (ho : o ∈ μ.support) :
        ∃ j k, let b := E.draw.codes.decode code j
          pick = some (Phase.index j k) ∧ P.acceptable i w (Competitor.table A (f o)) b.1 ∧
          P.offer i w B H d W.phase (f o) b (old k) ≤
            (12*c) * budget (R i.1) i.2 w q (Competitor.table A (f o)) y z := by
      obtain ⟨off,htr⟩ := tr o ho
      have hv := (valid o ho).enabled.mp he
      have htable : Competitor.table A (f o) = fun b => x o (proj (b.biUnion A))-off := by
        rw [htr]; rfl
      unfold pick
      rw [v.same o ho]
      apply P.proxy_win i w B H d W.phase (E.setup he) E.draw code old p (hf o) hv
        off htable hl hc rate (hit o ho hv)
      intro j k
      obtain ⟨hm,hL,heval⟩ := hp j k
      refine ⟨hm,hL,?_⟩
      have hh := heval (x o) off
      dsimp only at hh
      rw [←htr] at hh
      exact hh (hf o) (good o ho j k)
    obtain ⟨o,ho⟩ := nonempty_of_sum_ne_zero (μ.mass.trans_ne one_ne_zero)
    obtain ⟨j,k,heq,_⟩ := hwin o ho
    refine ⟨j,k,fun u hu => ?_⟩
    obtain ⟨j',k',heq',ha',hb'⟩ := hwin u hu
    have hh : (j,k) = (j',k') := finProdFinEquiv.injective (Option.some.inj (heq.symm.trans heq'))
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
    exact ⟨ha',fun _ => hb'⟩
  · obtain ⟨j⟩ := index_pair hn
    have hz (o) (ho : o ∈ μ.support) := E.zero (valid o ho) he
    refine ⟨j,j,fun o ho => ⟨?_,fun h => False.elim (h hz)⟩⟩
    exact (hz o ho).le.trans (mul_nonneg (mul_nonneg zero_le_two
      (P.deck.bands _ i.1.isLt).positive.le)
      (P.mass_nn i w (Competitor.table_submodular A (hf o) H.disjoint) _))

end
end SFM.Sparse.Parity.Plan


