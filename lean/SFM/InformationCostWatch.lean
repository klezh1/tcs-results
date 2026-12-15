module

public import SFM.InformationCostRetention

/-!
# Checking refresh triggers from retained rows

Both endpoints refer to the same birth, including when the last check
would immediately end an epoch. Only the rows and the stored history at
each endpoint enter the numerical tests.
-/

@[expose] public section
namespace SFM.InformationCost.Macro.Ready
open Finset Prior Budget Movement Information RelativeGain Resample
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y ι B σ τ ε L : Type} {S : List Q → Type}
    [Fintype B] [Fintype ι] [Fintype R]
    {P : Kernels.Problem Ω Code Q A R Y S} {M : Macro ι Q R Y B σ τ S}
    {π : Kernels.Law Ω ι} {z : σ} {T : ℕ}
    {a : Point ι R B T} {r r' : State ι Q σ}
    (D : Source ι Q σ ε) (hs : D.stores P π.sample M z)

include hs

theorem oriented_eq {u : Stop (M.history P π z T)}
    (v : Ready P M π z T u a r) (birth : Point ι R B T → ℕ)
    (hb : ∀ w, u.view w = u.view a → birth w = birth a) (f g : ι → Bool)
    (o : Option Bool) :
    prob (kernel (M.history P π z T).μ u.view a)
      (FilterTrigger.event (FilterTrigger.alive (D.log P M π z).erase birth u)
        (fun w => f w.1) (fun w => g w.1) o) =
    prob (r.rows v.positive).p
      (FilterTrigger.event ((D.now r).retained (birth a)) f g o) := by
  apply v.event
  intro w hw
  rw [FilterTrigger.event_iff, FilterTrigger.event_iff]
  exact and_congr (v.retention D hs birth hb hw) Iff.rfl

variable {I : Type*} {u u' : I → Stop (M.history P π z T)}
    {i : I} (birth : I → Point ι R B T → ℕ) (X : L → ι → Bool) (s : Scale)
    (v : Ready P M π z T (u i) a r)
    (hb : ∀ w, (u i).view w = (u i).view a → birth i w = birth i a)

include hb

theorem watch
    (hz : 1 - prob (r.rows v.positive).p ((D.now r).retained (birth i a)) ≤ s.p (-31360000))
    (hd : ∀ j k,
      let G := (D.now r).retained (birth i a)
      let p := (r.rows v.positive).p
      0 < gap G (X j) (X k) p → s.p (-32000064) ≤ gap G (X j) (X k) p / prob p G) :
    FilterTrigger.Ready (D.log P M π z).erase u birth (bits Prod.fst X) s i a := by
  refine ⟨hb, ?_, ?_⟩
  · rwa [v.kept D hs _ hb]
  · intro j k
    dsimp only
    unfold bits
    rw [v.gap_eq D hs _ hb, v.kept D hs _ hb]
    exact hd j k

theorem triggered (v' : Ready P M π z T (u' i) a r')
    (hu : ∀ x, (u i).time x ≤ (u' i).time x)
    (h : ∃ j k o, s.p (-960000) *
      gap ((D.now r).retained (birth i a)) (X j) (X k) (r.rows v.positive).p <
      |prob (r'.rows v'.positive).p
          (FilterTrigger.event ((D.now r').retained (birth i a)) (X j) (X k) o) -
       prob (r.rows v.positive).p
          (FilterTrigger.event ((D.now r).retained (birth i a)) (X j) (X k) o)|) :
    FilterTrigger.Changed (D.log P M π z).erase u u' birth (bits Prod.fst X) s i a := by
  have hb' (w) (hw : (u' i).view w = (u' i).view a) : birth i w = birth i a :=
    hb _ ((u i).refine (u' i) hu _ _ hw)
  obtain ⟨j,k,o,hh⟩ := h
  refine ⟨j,k,o,?_⟩
  unfold bits
  rw [v.gap_eq D hs _ hb, v.oriented_eq D hs _ hb, v'.oriented_eq D hs _ hb']
  exact hh

end
end SFM.InformationCost.Macro.Ready
