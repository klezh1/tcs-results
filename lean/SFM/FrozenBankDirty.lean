module

public import SFM.FrozenBankKept
public import SFM.FiniteMenuFoldStock
public import SFM.CenterUpdateSupport
public import SFM.RestrictionAuditOmitted

/-!
# Locating the primary cells affected by a reset

The trace of a moved coordinate is contained in an interval centered
at its birth position. Away from these intervals the local table,
signatures and omission rule all transfer. We include out-of-domain
cells in the exceptional set since they have no active rows.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Projection
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch
open BaseField BaseField.Windows FilterMesh
open scoped Classical
noncomputable section

variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Budget.Scale} {n m : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T R' T' : E.Row}
    {Z Z' : Finset (Index m)}
    {W : E.Watch R T Z} {Y : E.Watch R' T' Z'}
    {g g' : Ground m} (J : Projection W g) (J' : Projection Y g')
    (D : Design W.current E.slot n (mesh s)) (D' : Design Y.current E.slot n (mesh s))
    (w : Window (Index m) (mesh s))

local notation "h₀" => FilterMesh.width (Sigma.fst w)
local notation "low" => BaseField.Windows.lo h₀ (Sigma.snd w) - h₀/4
local notation "high" => BaseField.Windows.hi h₀ (Sigma.snd w) + h₀/4

def dirty (_J' : Projection Y g') (w : Window (Index m) (mesh s)) :=
  let h := FilterMesh.width w.1
  let a := lo h w.2 - h/4
  let b := hi h w.2 + h/4
  (Fintype.card (Index m) : ℝ) < s.p 2240064 ∨ ¬(a ≤ 1 ∧ 0 < b ∧ a ≤ b) ∨
    ∃ x ∈ Y.moved, a ≤ E.first.p (.inr x) + 5*s.p (-31360000) ∧
      E.first.p (.inr x) - 5*s.p (-31360000) ≤ b

theorem reuse_primary (hZ : Z ⊆ Z') (hh : Common D D') (hw : ¬dirty J' w) :
    SamePrimary J J' D D' w ∧ Admits J J' w := by
  unfold dirty at hw
  dsimp only at hw
  obtain ⟨hs,hq⟩ := not_or.mp hw
  obtain ⟨ht,hk⟩ := not_or.mp hq
  obtain ⟨ha,hb,hab⟩ := not_not.mp ht
  obtain ⟨v,h,h'⟩ := hh (le_of_not_gt hs)
  have hc (x) (hx : x ∈ Y.moved) :
      (W.current.q (.inr x) < low ∧ Y.current.q (.inr x) < low) ∨
      (high ≤ W.current.q (.inr x) ∧ high ≤ Y.current.q (.inr x)) := by
    have hw : |W.current.q (.inr x) - E.first.p (.inr x)| ≤ 5*s.p (-31360000) :=
      W.current.q_birth _
    have hy : |Y.current.q (.inr x) - E.first.p (.inr x)| ≤ 5*s.p (-31360000) :=
      Y.current.q_birth _
    rcases lt_or_ge (E.first.p (.inr x) + 5*s.p (-31360000)) low with hl|hl
    · exact .inl ⟨by linarith only [hl,(abs_le.mp hw).2],
        by linarith only [hl,(abs_le.mp hy).2]⟩
    have hu : high < E.first.p (.inr x) - 5*s.p (-31360000) :=
      lt_of_not_ge fun hu => hk ⟨x,hx,hl,hu⟩
    exact .inr ⟨by linarith only [hu,(abs_le.mp hw).1],
      by linarith only [hu,(abs_le.mp hy).1]⟩
  have hm (i : Segment J low high) : J.delegate i ∉ Y.moved := by
    intro hi
    rcases hc (J.delegate i) hi with p|p
    · exact p.1.not_ge i.property.1
    · exact i.property.2.not_ge p.1
  exact ⟨SamePrimary.reset (clean J J' hZ ha hb hab hc) hZ hm h h' W.high_slot.1 Y.high_slot.1,
    omitted_reset J J' h₀ w.2 hZ hm⟩

theorem reuse_quiet {Y : E.Watch R T' Z'} (J' : Projection Y g')
    (D' : Design Y.current E.slot n (mesh s))
    (hZ : Z = Z') (hp : W.position = Y.position) (hg : g = g')
    (hbank : ∀ j z i, (D.bank j).raw z i = (D'.bank j).raw z i)
    (haux : D.aux = D'.aux) :
    SamePrimary J J' D D' w ∧ Admits J J' w :=
  ⟨SamePrimary.quiet (quiet_clean J J' hZ hp hg _ _) hbank haux,
    omitted_quiet J J' h₀ w.2 hZ⟩

end
end SFM.LiveProgress.Reset.Projection

