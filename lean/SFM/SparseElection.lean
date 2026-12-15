module
public import SFM.SparseTrialPrice
public import SFM.FiniteMenuSparseControl

/-!
# The public election at one row

An unoccupied strip list never needs to be read. It is represented by
a zero launch bit and an unused word with the ordinary finite alphabet.
A positive launch uses observations from the paid strip addresses,
before any pilot measurements.
-/

@[expose] public section
namespace SFM.Sparse.Parity.Plan
open Finset BaseField SlabSlack Kernels FiniteMenu FiniteMenu.Trial FiniteMenu.Parameters FiniteMenu.Catalogue
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K M b : ℕ} {q : ι → ℝ}
  {R : ℕ → ℝ} {h : ℕ → ℕ} {U : Finset ι} {φ : ℕ → ι → ℝ} {ζ ε : ℝ}
  (P : Plan q φ K M h R ζ U ε b) (i : Families K) (w : Rows M)
  {n m : ℕ} (ν : Law (Fin m)) (G : Global n) (proj : Finset ι → Addr n)
  (l : List (Addr n))

structure Election where
  active : Bool
  draw : PublicDraw (Fin (repeats n) → P.Ticket i w × Fin m) G.letters
  setup : active = true → Setup (joint (P.law i w) ν) (P.billForm i w proj)
    (fun a => P.twiceForm i w proj a.1) G.target G.aggregate G.numbers (cutoff (h i.1)) l

namespace Election

variable {P i w ν G proj l} (E : P.Election i w ν G proj l)
  {f : Finset ι → ℝ}

structure Valid (hf : IsSubmodular f) : Prop where
  enabled : E.active = true ↔ 0 < P.survey.bill f i w
  law : ∀ hp : 0 < P.survey.bill f i w,
    E.draw.abstractLaw =
      trials ((P.fresh i w ν hf hp).publicDraw (P.fresh_covers i w ν hf hp)) (repeats n)

theorem zero {hf : IsSubmodular f} (h : E.Valid hf) (he : E.active ≠ true) :
    P.survey.bill f i w = 0 :=
  le_antisymm (le_of_not_gt (mt h.enabled.mpr he)) (P.nonneg i w hf)

end Election

theorem election (hh : 4*h i.1 ≤ G.bound) (hd : cutoff (h i.1) ≤ G.bound)
    (hν : ν.support.card ≤ G.bound)
    (paid : w ∈ occupied U q (R i.1) M i.2 → P.addresses i w proj ⊆ l.toFinset) :
    ∃ launch : Menu.Signs G.I → P.Election i w ν G proj l,
      ∀ (x : Addr n → ℝ) (off : ℝ) {f : Finset ι → ℝ} (hf : IsSubmodular f),
        f = (fun A => x (proj A)-off) → (launch (observe G.target x l)).Valid hf := by
  by_cases hu : w ∈ occupied U q (R i.1) M i.2
  · obtain ⟨fire,hf⟩ := P.sparse_control i w ν G proj hh hd (paid hu) hν
    refine ⟨fun r => ⟨(fire r).1,(fire r).2,fun _ =>
      P.sparse_setup i w ν G proj hh hd (paid hu)⟩,?_⟩
    intro x off f hs he
    subst f
    exact ⟨(hf x off hs).1,fun hp => ((hf x off hs).2 hp).law⟩
  · let μ := trials (joint (P.law i w) ν) (repeats n)
    have hk : μ.support.card ≤ G.letters :=
      (P.trial_count i w ν (repeats n)).trans (sparse_letters (by omega) hν)
    let d : PublicDraw _ G.letters := ⟨μ,Lottery.ofBound _ hk⟩
    refine ⟨fun _ => ⟨false,d,by simp⟩,?_⟩
    intro x off f hs _
    have hz := P.blank f i hu
    refine ⟨?_,fun hp => False.elim (hp.ne' hz)⟩
    simp [hz]

end
end SFM.Sparse.Parity.Plan

