module

public import SFM.CenterUpdateOuterWitnesses
public import SFM.LiveProgressModel

/-!
# The three motion regimes on every measured direct pair
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Projection
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch
open scoped Classical
noncomputable section

variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Budget.Scale} {n m : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T : E.Row} {Z : Finset (Index m)}
    {W : E.Watch R T Z} {g : Ground m} (J : Projection W g)

local notation "H₀" => W.current

theorem exterior (i j : J.active.Index) {d : ℝ}
    (hd : boosted J.active E.slot (s.p (-14912000)) i j ≤ d) :
    (H₀).now.raw (J.active.mark i) (J.active.mark j) ≤ s.p 800001 * d ∨
    (1 ≤ s.p 31232001 * d ∧
      ((H₀).now.d (J.active.mark i) (J.active.mark j) ≤ s.p 15872001 * d ∨
        (1 ≤ s.p 16128513 * d ∧ ∃ S : Finset (Index m),
          Movement.Witnesses (s.p (-960000)) (H₀).now.p (J.active.mark i) (J.active.mark j) S ∧
            (s.n / s.p 320000)/2 ≤ (S.card : ℝ)))) := by
  rcases W.current.classify E.slot (J.active.mark i) (J.active.mark j) hd with
      hs | ⟨hf,ho⟩ | hh
  · exact .inl hs
  · exact .inr ⟨hf,.inl ho⟩
  · exact .inr ⟨hh.floor,.inr ⟨hh.dense,W.witnesses hh⟩⟩

end
end SFM.LiveProgress.Reset.Projection
