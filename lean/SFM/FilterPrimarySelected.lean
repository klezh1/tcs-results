module
public import SFM.FilterPrimarySizes
public import SFM.BaseFieldSelected

/-!
# From a pooled public observation to one installed primary order

The only row hypotheses are success of the sampled word and accuracy
of its anchor measurements. The finite-menu sign vector selects the
same armed scene throughout the support.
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

theorem selected (h : Large s n) (hv : Fintype.card V ≤ n+2) (hs : Fintype.card α ≤ n)
    (ha : Listed M.numbers ((A:ℝ)^2))
    (hb : ∀ a, T.accepted i a = true →
      (Y a).Built (R.primaryScene P w.1 x hA (T.word i a)).mainWitness
        (prior P.layout (width w.1) w.2))
    (hp : ∀ a, T.accepted i a = true → (Y a).acts ⊆ pool)
    (hm : ∀ a, T.accepted i a = true →
      Nonempty ((Y a).Measured (prior P.layout (width w.1) w.2)
        (RestrictionAudit.expand ρ) M m Lk.phase))
    (hl : l ⊆ m) (rp : Reply ν f M.target m)
    (hf : ∀ o ∈ U.frame.ν.support, ¬ T.failure x A i o)
    (ht : ∀ o ∈ U.frame.ν.support, ∀ I : Instruction α P.Index, I.anchor ∈ pool →
      I.cost P.layout.A (U.frame.V o).f (Lk.phase I) ≤ I.target P.layout.A (U.frame.V o).f) :
    Nonempty (R.Selected P U.frame w hA pool Lk.phase) := by
  obtain ⟨S⟩ := T.scores x hA i Y Lk.phase ha hm
  have good (o : Ω) (ho : o ∈ ν.support) (a : Fin L) (h' : T.accepted i a = true) :
      (Y a).good (U.frame.V o).f Lk.phase := by
    intro I hI
    obtain ⟨J,hJ,rfl⟩ := List.mem_map.mp hI
    apply ht o ho
    rw [Instruction.anchor_anchor]
    exact hp a h' (List.mem_map_of_mem hJ)
  obtain ⟨a,_,acc,cost⟩ := S.common h hv hs hb hl rp.signs rp.same hf good
  exact ⟨⟨T.offer acc,x,(T.word i a).2,Y a,hb a acc,hp a acc,cost⟩⟩

end
end SFM.LiveProgress.Reset.Design.Launch
