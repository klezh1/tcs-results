module
public import SFM.EpochCountsTrace

/-!
# Induction on the register contents

This induction exposes only a setup followed by work visits, all on one
fixed positive path. Each induction step carries the silent ticks between
the previous visit and its successor.
-/

@[expose] public section
namespace SFM.Prior.Control.Program.Valid
open Finset Budget Movement Resample RestrictionAudit InformationCost Information
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι I J B : Type} [Fintype ι] [Fintype I] [Fintype B]
  {H : Ground n → Type} {s : Scale} {D : Grid s n} {ρ : Access D ι H}
  {M : Kernels.Menu (SetAt n) I J}
  {F : Program T ι B H M} {A : Review T ι H} {π : Input n ι}
  {a : Point ι (Reply I) B T} {t : ℕ} {u : Node T ι H}
  {g : Ground n} {b : ℕ} {E : Epoch g ι} {d : H g}

variable (v : F.Valid A s π) (c : F.Records A π ρ)
include v c

theorem chain (Z : ℕ → ∀ g, ℕ → Registers s D ι g → Prop)
    (first : ∀ j r, ∀ w : F.Here π a j r, ∀ g, r.data.stage = .setup g →
      ∀ k, j < k → k ≤ T → F.Busy π a j k → Z k g j (Registers.start s D g (r.rows w.positive)))
    (step : ∀ j r, ∀ w : F.Here π a j r, ∀ g b E d, r.data.stage = .work g b E d →
      Z j g b (ρ g d) → ∀ k, j < k → k ≤ T → F.Busy π a j k →
      Z k g b ((ρ g d).after (target π) b j (r.rows w.positive) E (F r).marking))
    (w : F.Here π a t u) (he : u.data.stage = .work g b E d) :
    Z t g b (ρ g d) := by
  refine trace (fun j r => ∀ g b E d, r.data.stage = .work g b E d → Z j g b (ρ g d))
    (by intro g b E d h; cases h) ?_ w g b E d he
  intro j hj r hr ih l hl hbusy hk g' b' E' d' h
  have htime : r.data.past.time = j := v.ordered.time hr
  have hc := v.instructions hr c hj
  have hp : j < j + l.length := Nat.lt_add_of_pos_right (hl.1.symm ▸ Nat.succ_pos _)
  obtain ⟨_,hprev⟩ := ((v.offer _ hj r (v.at_node hr) hr.positive).after l hl).nested
    g' b' E' d' h
  rcases hprev with ⟨hs,hb⟩ | ⟨E₀,d₀,hs,_⟩
  · subst b'
    rw [hc.initial _ hs _ hl _ _ h,htime]
    exact first _ _ hr _ hs _ hp hk.time hbusy
  · rw [hc.update _ _ _ _ hs _ hl _ _ h,htime]
    exact step _ _ hr _ _ _ _ hs (ih _ _ _ _ hs) _ hp hk.time hbusy

theorem origin (w : F.Here π a t u) (he : u.data.stage = .work g b E d) :
    ∃ r, ∃ v : F.Here π a b r, r.data.stage = .setup g ∧
      (ρ g d).frozen.μ = r.rows v.positive := by
  refine v.chain c (fun _ g b R => ∃ r, ∃ v : F.Here π a b r, r.data.stage = .setup g ∧
    R.frozen.μ = r.rows v.positive) ?_ ?_ w he
  · exact fun j r h g hh _ _ _ _ => ⟨r,h,hh,rfl⟩
  · intro _ _ _ _ _ _ _ _ h _ _ _ _
    rw [Registers.after_μ]
    exact h

end
end SFM.Prior.Control.Program.Valid
