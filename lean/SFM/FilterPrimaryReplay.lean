module
public import SFM.FilterPrimaryFiber

/-!
# Selecting a primary entry after another oracle reply

Only the surviving rows need to avoid the original bad event. A trial
is selected from its calibrated affine signs at the new history. Its
scene was installed at the earlier history, with the same addresses.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design.Launch
open Finset CenterUpdate RelativeGain BaseField BaseField.Windows FilterMesh FilterPilot
open Widths FiniteMenu FiniteMenu.Catalogue InformationCost
open scoped Classical
noncomputable section

variable {V Ω σ κ α β : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d A L K : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] {R : Design H k n d} {P : H.Active α}
  [LinearOrder β] {r : α ↪ β}
  {ν : SlabSlack.Law Ω} {f : Ω → Finset (Fin n) → ℝ}
  {l : List (Finset (Fin n))} {ρ : RestrictionAudit.Labels (Fin n) α}
  {M : Global n} {D : Site ν f M.target l ρ P.layout}
  {U : D.Measurements r (scale P k)} {w : Window V d}
  (T : R.Launch P U w L K) (x : Region (width w.1) w.2 P.layout.q)
  (hA : 0 < A) (i : Fin K)
  (Y : ∀ a, (R.primaryScene P w.1 x hA (T.word i a)).Design (block P.layout (width w.1) w.2))
  {pool : List (Instruction α P.Index)} {m : List (Addr n)}
  (Lk : InternalPrice.Install.Lookup P.layout.A (RestrictionAudit.expand ρ) pool m)
  {β' : Type} [LinearOrder β'] {r' : α ↪ β'}
  {ν' : SlabSlack.Law Ω} {D' : Site ν' f M.target m ρ P.layout}
  (U' : D'.Measurements r' (scale P k))

theorem replay (sub : ν'.support ⊆ ν.support)
    (h : Large s n) (hv : Fintype.card V ≤ n+2) (hs : Fintype.card α ≤ n)
    (ha : Listed M.numbers ((A:ℝ)^2))
    (hb : ∀ a, T.accepted i a = true →
      (Y a).Built (R.primaryScene P w.1 x hA (T.word i a)).mainWitness
        (prior P.layout (width w.1) w.2))
    (hp : ∀ a, T.accepted i a = true → (Y a).acts ⊆ pool)
    (hm : ∀ a, T.accepted i a = true →
      Nonempty ((Y a).Measured (prior P.layout (width w.1) w.2)
        (RestrictionAudit.expand ρ) M m Lk.phase))
    (hl : l ⊆ m)
    (hf : ∀ o ∈ ν'.support, ¬ T.failure x A i o)
    (ht : ∀ o ∈ ν'.support, ∀ I : Instruction α P.Index, I.anchor ∈ pool →
      I.cost P.layout.A (U'.frame.V o).f (Lk.phase I) ≤ I.target P.layout.A (U'.frame.V o).f) :
    Nonempty (R.Selected P U'.frame w hA pool Lk.phase) := by
  obtain ⟨S⟩ := T.scores x hA i Y Lk.phase ha hm
  have good (o : Ω) (ho : o ∈ ν'.support) (a : Fin L) (h' : T.accepted i a = true) :
      (Y a).good (U.frame.V o).f Lk.phase := by
    rw [← fiber_table P U U' sub o ho]
    intro I hI
    obtain ⟨J,hJ,rfl⟩ := List.mem_map.mp hI
    apply ht o ho
    rw [Instruction.anchor_anchor]
    exact hp a h' (List.mem_map_of_mem hJ)
  have hall (o : Ω) (ho : o ∈ ν'.support) :=
    S.picked h hv hs hb hl o (sub ho) (hf o ho) (good o ho)
  obtain ⟨o,ho⟩ := RelativeGain.Rows.nonempty ν'
  obtain ⟨a,hpick,acc,_⟩ := hall o ho
  rw [← D'.reply.same o ho] at hpick
  refine ⟨⟨R.laterOffer P U U' sub (w := w) (T.offer acc),x,
    (T.word i a).2,Y a,hb a acc,hp a acc,?_⟩⟩
  intro u hu
  obtain ⟨b,hb',_,hw⟩ := hall u hu
  rw [← D'.reply.same u hu,hpick] at hb'
  cases Option.some.inj hb'
  rw [fiber_table P U U' sub u hu]
  exact hw

end
end SFM.LiveProgress.Reset.Design.Launch
