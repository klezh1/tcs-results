module

public import SFM.InternalPriceNode
public import SFM.InternalPriceInactive

/-!
# The internal price tests of the unchanged reference order

The actual reference policy is tested alongside the empty exchange.
Both are candidates at the same node with the same records.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset InformationCost RestrictionAudit LiveProgress RelativeGain InternalPrice
open scoped Classical
noncomputable section

variable {n T : ℕ} {Ω : Type} [Fintype Ω] {H : Ground n → Type}
    (M : FiniteMenu.Global n) (x : Ω → {f : SetAt n → ℝ // IsSubmodular f})
    (B : Type) [Fintype B] (s : Budget.Scale) (u : Node T Ω H) (hu : u.positive)
    {g : Ground n} (E : Epoch g Ω) (ha : E.admitted (u.rows hu) s)
    {ι σ β : Type} [Fintype ι] [Fintype σ] [DecidableEq ι] [LinearOrder β]
    {D : Slab.Layout (Fin E.restriction.size) ι σ}
    {r : Fin E.restriction.size ↪ β} {t : Slab.Scale ι}
    (C : Site.Reached (supported (u.rows hu) E.keep (E.retained_pos _ s ha))
      (fun a => (x a).val) M.target u.paid E.restriction D)
    (V : C.site.Measurements r t)

theorem reference_prices_at_node
    (h : V.frame.Positive)
    (ht : ((source T Ω H).now u).time ≤ T)
    (hb : ∃ b, ∀ o, E.keep o ↔ ∀ j, b ≤ j → j ≤ ((source T Ω H).now u).time →
      ¬ ((source T Ω H).now u).fresh j o)
    (stable : E.Stable (fun o => designated (x o).val) (u.rows hu) s)
    (hn : s.n = n)
    (hg : t.g₀⁻¹ ≤ s.p 32000705) (hw : t.w⁻¹ ≤ s.p 31999681)
    (hd : (D.depth : ℝ) ≤ s.p 1)
    (hedge : (V.frame.reference.family h).EdgeControl (s.p 32000) (s.p (-31680000)))
    (Y : V.frame.PaidTerms M (fun o => (x o).val) u.paid)
    (hsize : ∀ i, (D.region i).card ≤ FilterTail.slabSize s)
    (hc : Fintype.card σ ≤ n) :
    PhysicalTests.{0,0,0,0,0,0,0,0,0,0,0,0,0} s (testsAt M x B s u hu)
      (V.frame.reference.family h) := by
  have data := price_source_at_node M x s u hu E ha C V V.frame.reference h
    ht hb stable hn hg hw hd (s.nn 32000705) hedge
  have hm : Fintype.card (Fin E.restriction.size) ≤ n := by
    rw [Fintype.card_fin]
    exact E.restriction.size_le
  have hdepth := (Rates.depth_limit D s hn hd).trans M.ground_le
  have hg' : 2 ≤ M.bound := ((by decide : 2 ≤ 32).trans (Rates.size_limit s hn)).trans M.ground_le
  obtain ⟨v,hv,sv,ev⟩ := Y.theta_aggregate hg'
  choose b hmem hsup he using Y.allowance hdepth
  obtain ⟨P⟩ := reference_reader E.restriction.labels M hm (V.frame.reference.family h) x
    (fun o ho => (V.table o ho).trans (FiniteMenu.Local.table_eq E.restriction.labels (x o).val))
    Y.count b hmem hsup (fun o ho i => he i o ho) hsize
  let Q := inactive_reader M (V.frame.reference.family h) x u.paid
  have hone : ((1:ℕ) : ℝ) ≤ Rates.allowance s :=
    le_trans (Nat.cast_le.mpr (by omega)) (Rates.reference_length s)
  exact Reader.candidates B (n^50) u hu P inactive Q data
    (by omega) le_rfl (Rates.reference_length s) hone
    (Rates.reference_tape s hn hm hc) (Rates.tape s hn hone (Nat.zero_le _))
    (fun o ho j hj => (C.site.reply.same o ho).symm.trans (C.site.reply.same j hj)) v hv sv ev
    (fun _ _ => []) (fun o _ _ _ i => by
      change (∑ _ : Empty, _) = (V.frame.V o).b i - (V.frame.V o).b i
      simp) (fun _ _ j => Empty.elim j) (fun _ _ j => Empty.elim j)

end
end SFM.Prior.Control
