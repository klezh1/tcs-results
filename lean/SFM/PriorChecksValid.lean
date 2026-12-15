module

public import SFM.PriorChecks

/-!
# Preservation under an ordinary check

The successful case spends one unit of either the permanent dimension
or the graph rank. On failure the controller still pays for the action
and becomes absorbing. There is no hidden assumption on failure paths.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget Movement RestrictionAudit InformationCost
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} {H : Ground n → Type}

variable {I J B : Type} [Fintype ι] [Fintype B]
    {M : Kernels.Menu (SetAt n) I J}

variable {s : Scale} {π : Input n ι} {u : Node T ι H} {A : Review T ι H}
    {q : Proposal T ι B H M}

variable {D : Task T ι H} {g : Ground n} {t : ℕ} {l : Tape I B}

namespace examine
variable {g' : Ground n} {ok : ι → Bool} {perm : Prop}
local notation "p" => (examine (B := B) (M := M) u g' ok perm)
local notation "v" => (Proposal.finish p π u l)

theorem accepted (hi : (D.review s π).invariant s π t u) (hu : u.positive)
    (ho : ¬stopped u) (hb : ¬begins u)
    (hd : g'.size + (if perm then 1 else 0) ≤ dimension u)
    (good : ∀ i, 0 < u.weight i → ok i = true → Retains g'.labels (target π i))
    (hl : (p).supports π u l)
    (debit : (p).plan.passes u l → (v).data.stage = .openGround g' →
      D.rating s π (v) < D.rating s π u) :
    Accepted (D.review s π) s π u (p) l := by
  have hz := hi.1.2.1
  have he := below_cap hz ho
  have hw := unchanged hl
  have hc : ((v).paid.length : ℝ) ≤ posted (v) := by rw [hw.1,hw.2]; exact hz.balance
  have hq : posted (v) ≤ posted u + (p).price s u := by
    rw [hw.1,price s hb,add_zero]
  have hdim : (if perm then 1 else 0) ≤ dimension u :=
    (Nat.le_add_left _ _).trans hd
  rcases next hu hl with ⟨hk,hs,hr⟩|⟨hk,hs⟩
  · refine ⟨open_legal hs (fun i hi => good i (hr i hi).1 (hr i hi).2) hc
      (hw.1.trans_lt he),?_,?_,.inr ⟨fun h => h.elim ho he.not_ge,
        .inr ⟨hw.1.ge,debit hk hs⟩⟩,no_work _ u (v) (fun _ _ _ _ h => by cases hs.symm.trans h),
        ?_,hq⟩
    · simp [Task.review,hs]
    · intro _ _
      simp [alive,hs]
    · change dimension (v) + (if perm then 1 else 0) ≤ _
      unfold dimension at *
      rw [hs]
      exact hd
  · have ht : stopped (v) := by simp [stopped,hs]
    have hleg : Legal s π (v) := by
      refine ⟨hc,fun _ => ht,?_,?_,?_⟩ <;> simp [hs]
    refine ⟨hleg,?_,fun _ h => (hk h).elim,.inl (.inl ht),
      no_work _ u (v) (fun _ _ _ _ h => by cases hs.symm.trans h),?_,hq⟩
    · simp [Task.review,hs]
    · change dimension (v) + (if perm then 1 else 0) ≤ _
      have hh : dimension (v) = 0 := by simp [dimension,hs]
      rw [hh,zero_add]
      exact hdim

variable [Fintype I]

theorem admissible (A : Review T ι H) (hu : u.positive)
    (hp : perm → Ordinary.Eligible s (target π) u hu (p).plan)
    (ha : ∀ i, ¬FilterBirth.atNode (bits (target π)) Sum.inl s n (source T ι H) u i →
      (perm → ok i ≠ false) → ok i ≠ false) : Admissible A s π u hu (p) := by
  have hn := A.hn
  refine ⟨show 1 ≤ n^50 from one_le_pow₀ (by omega),fun _ => rfl,hp,
    zero_risk _ _ _ _ (fun _ _ => id),?_,fun h => ((show (0:ℝ) < 0 from h).false.elim)⟩
  intro l hl i hi hg _ hf
  apply pass_if (p).plan hl i hi
  rw [first] at hf ⊢
  exact ha i hg hf

end examine
end
end SFM.Prior.Control
