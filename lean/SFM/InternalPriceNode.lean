module

public import SFM.InternalPriceExecutionTests
public import SFM.RelativeGainNode
public import SFM.RestrictionAuditSite

/-!
# Launching the internal readings at the current work node

The retained prior uses precisely the positive rows of the ordinary
posterior on the current epoch. Both internal readings use the epoch's
recorded addresses and the same inclusive erase history.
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

theorem price_source_at_node {J : Type} (F : V.frame.Setting J) (h : V.frame.Positive)
    (ht : ((source T Ω H).now u).time ≤ T)
    (hb : ∃ b, ∀ o, E.keep o ↔ ∀ j, b ≤ j → j ≤ ((source T Ω H).now u).time →
      ¬ ((source T Ω H).now u).fresh j o)
    (stable : E.Stable (fun o => designated (x o).val) (u.rows hu) s)
    (hn : s.n = n)
    (hg : t.g₀⁻¹ ≤ s.p 32000705) (hw : t.w⁻¹ ≤ s.p 31999681)
    (hd : (D.depth : ℝ) ≤ s.p 1)
    (hR : (F.family h).R ≤ s.p 32000705)
    (hedge : (F.family h).EdgeControl (s.p 32000) (s.p (-31680000))) :
    Source (F.family h) s (u.rows hu) (trim (u.rows hu) E.keep) (labelsAt x) E.address
      ((source T Ω H).words (labelsAt x) s n T u) n := by
  let R := (source T Ω H).now u
  have heq : R.weight R.time = u.weight := (source T Ω H).now_weight u
  have hw' : ∀ o, (u.rows hu).p o = R.weight R.time o / ∑ j, R.weight R.time j := by
    rw [heq]
    exact fun _ => rfl
  obtain ⟨b,hb⟩ := hb
  have check := E.rows (u.rows hu) (fun o => designated (x o).val) hn ht
    R.weight R.fresh hw' ⟨b,fun i _ => hb i⟩ ha stable
  have hcard : (Fintype.card (Fin E.restriction.size) : ℝ) ≤ s.n := by
    rw [Fintype.card_fin,hn]
    exact_mod_cast E.restriction.size_le
  exact Source.of_rows (F.family h) check rfl (E.launch_bit C V) hedge hcard hg hw hd hR

end
end SFM.Prior.Control
