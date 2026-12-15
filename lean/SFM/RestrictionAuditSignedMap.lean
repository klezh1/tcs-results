module

public import SFM.RestrictionAuditSignedRows
public import SFM.InternalPriceReceipts

/-!
# Mapping the visit geometry back to recorded addresses

The dense witnesses are distinct original labels. They need not
survive in the smaller active restriction.
-/

@[expose] public section
namespace SFM.PriceTransport.Register
open Finset Movement RestrictionAudit CenterUpdate
open scoped Classical
noncomputable section

variable {Ω L I V : Type} [Fintype Ω] [Fintype L]
    {μ : Resample.Law Ω} {X : L → Ω → Bool} {G : Ω → Prop}
    {s : Budget.Scale} {n R t : ℕ} {W : ℕ → Ω → ℝ} {erase : ℕ → Ω → Prop}
    {label : I → L} {v : Visit V Ω}

/-- Each visit vertex retains its earlier address in the original ground set. -/
structure Matches (v : Visit V Ω) (μ : Resample.Law Ω) (X : L → Ω → Bool)
    (G : Ω → Prop) (e : V → L) : Prop where
  injective : Function.Injective e
  bits : ∀ i, v.X i = X (e i)
  law : v.law = μ
  keep : v.G = G

def Geometry (s : Budget.Scale) (v : Visit V Ω) (i j : V) (d : ℝ) :=
    v.raw i j ≤ s.p 800001 * d ∨
    (1 ≤ s.p 31232001 * d ∧
     (v.d i j ≤ s.p 15872001 * d ∨
      (1 ≤ s.p 16128513 * d ∧ ∃ S, Witnesses (s.p (-960000)) v.p i j S ∧
       (s.n / s.p 320000) / 2 ≤ S.card)))

variable {e : V → L}

theorem Matches.link (A : Matches v μ X G e)
    (h : RelativeGain.Rows.Check s n R t μ X W erase (trim μ G) label)
    (i j : I) (x y : V) (hx : label i = e x) (hy : label j = e y)
    {d : ℝ} (hd : 0 ≤ d) (hD : Geometry s v x y d) :
    link μ X (InformationCost.rowRecords X W erase s n R t) (trim μ G) s (label i) (label j) d := by
  refine ⟨hd,?_⟩
  rcases hD with hD | ⟨hf,hD|⟨hh,S,hw,hs⟩⟩
  · refine .inl ⟨h.conditional i j,?_⟩
    rw [trim_prob,trim_gap,hx,hy,← A.bits,← A.bits,← A.law,← A.keep]
    exact hD
  · refine .inr ⟨hf,.inl ⟨h.ordinary i j,?_⟩⟩
    rw [hx,hy,← A.bits,← A.bits,← A.law]
    exact hD
  · refine .inr ⟨hf,.inr ⟨hh,S.image e,?_,?_⟩⟩
    · intro a ha
      obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
      simp only [hx,hy,means,← A.bits,← A.law]
      exact hw k hk
    · rw [card_image_of_injective S A.injective]
      exact hs

end
end SFM.PriceTransport.Register
