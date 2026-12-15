module

public import SFM.RestrictionAuditSigned

/-!
# From the launch journal to movement on the sampled space

Edges are priced at the launch posterior, where the journal decoders
only need to work on positive rows. Pulling them back to the space of
experiment traces and completing them at impossible rows preserves
both the edge inequalities and the energy drop.
-/

@[expose] public section
namespace SFM.RestrictionAudit
open Finset Movement RelativeGain Resample PriceTransport
open scoped Classical
noncomputable section

variable {Ω V T I L U : Type} {Z : U → Type}
    [Fintype Ω] [Fintype V] (μ : Law Ω) (X : L → Ω → Bool)
    (R : Records Ω U Z) (G : Ω → Prop) (A : Factors)

def LocalEdge (b m : ℝ) (i j : L) (D : ℝ) : Prop :=
  0 ≤ D ∧
    ((LocalCover μ R G (X i) (X j) A.retainedScale ∧
      gap G (X i) (X j) μ.p / prob μ.p G ≤ A.short * D) ∨
     (1 ≤ A.floor * D ∧
      ((LocalCover μ R (fun _ => True) (X i) (X j) A.ordinaryScale ∧
        gap (fun _ => True) (X i) (X j) μ.p ≤ A.regular * D) ∨
       (1 ≤ A.dense * D ∧ ∃ S, Witnesses b (means X μ.p) i j S ∧ m ≤ S.card))))

def LocalAdmissible (Y : I → Ω → Bool) (arc : I → I → ℝ → Prop) (b m : ℝ) : Prop :=
  ∀ i j d, arc i j d → ∃ x y, SameBitMotion (Y i) (X x) ∧ SameBitMotion (Y j) (X y) ∧
    LocalEdge μ X R G A b m x y d

variable {μ X R G A} {b m d : ℝ} {ν : Law V} {π : V → Ω}

theorem LocalEdge.lift {i j : L} (h : LocalEdge μ X R G A b m i j d)
    (p : Projects μ ν π) :
    Edge ν (RelativeGain.bits π X) (complete ν (pull π R)) (fun a => G (π a)) A b m i j d := by
  refine ⟨h.1,?_⟩
  rcases h.2 with ⟨hc,hg⟩|⟨hf,⟨hc,hg⟩|⟨hd,S,hw,hs⟩⟩
  · refine .inl ⟨p.covered hc,?_⟩
    unfold RelativeGain.bits
    rw [p.gap_eq, p.probability]
    exact hg
  · refine .inr ⟨hf,.inl ⟨p.covered hc,?_⟩⟩
    exact (p.gap_eq (fun _ => True) (X i) (X j)).le.trans hg
  · refine .inr ⟨hf,.inr ⟨hd,S,?_,hs⟩⟩
    rw [p.means_eq]
    exact hw

omit [Fintype Ω] [Fintype V] in
private theorem same_pull {x y : Ω → Bool} (h : SameBitMotion x y) (π : V → Ω) :
    SameBitMotion (fun a => x (π a)) (fun a => y (π a)) := by
  rcases h with rfl | ⟨⟨c,rfl⟩,⟨e,rfl⟩⟩
  · exact .inl rfl
  · exact .inr ⟨⟨c,rfl⟩,⟨e,rfl⟩⟩

theorem LocalAdmissible.lift {Y : I → Ω → Bool} {arc : I → I → ℝ → Prop}
    (h : LocalAdmissible μ X R G A Y arc b m) (p : Projects μ ν π) :
    Coupling.Admissible (μ := ν) (G := fun a => G (π a))
      (RelativeGain.bits π X) (complete ν (pull π R)) A (RelativeGain.bits π Y) arc b m := by
  intro i j w hw
  obtain ⟨x,y,hx,hy,he⟩ := h i j w hw
  exact ⟨x,y,same_pull hx π,same_pull hy π,he.lift p⟩

variable [Fintype U] [∀ l, Fintype (Z l)] [Fintype L]

theorem complete_decrease (μ : Law Ω) (τ : Ω → T) (X : L → Ω → Bool)
    (R : Records Ω U Z) (b n : ℝ) :
    decrease μ τ X (complete μ R) b n = decrease μ τ X R b n := by
  have hn (a : Ω) (x : Ω) (hx : μ.p x = 0) : kernel μ τ a x = 0 := by simp [kernel,hx]
  simp only [decrease, RelativeGain.energy_eq μ R X b n (fun _ h => h),
    RelativeGain.energy_eq μ R X b n (hn _)]

end
end SFM.RestrictionAudit
