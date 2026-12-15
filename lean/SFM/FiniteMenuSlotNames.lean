module

public import SFM.FiniteMenuRow
public import SFM.FiniteMenuBirthTrack
public import SFM.FrozenBankQuiet

/-!
# The active quotient seen from birth labels
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Projection
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch Sparse.Parity.Local
open scoped Classical
noncomputable section

variable {L Ω γ : Type} [Fintype L] [Fintype Ω] [Fintype γ] [DecidableEq γ]
    {s : Budget.Scale} {n m : ℕ} {E : Host.Epoch s n (Index m) L Ω}
    {R T R' T' : E.Row} {Z Z' : Finset (Index m)}
    {W : E.Watch R T Z} {Y : E.Watch R' T' Z'} {g g' : Ground m}
    (J : Projection W g) (J' : Projection Y g')
    (ρ : Labels γ (Fin m))

theorem all_names : full J.names := by
  intro i
  refine ⟨g.rep (J.active.leader i), ?_⟩
  rw [J.names_eq (g.valid _),J.active.mem_atom.mp (J.active.inside i)]

omit [DecidableEq γ] in
theorem project_eq : project J ρ = expand ρ ∘ expand J.names := by
  funext U
  rw [project,RelativeGain.Masks.project,expand_compose,← J.names_expand]
  rfl

theorem record_eq {φ : J.active.Index → ℝ} {ψ : J'.active.Index → ℝ}
    {a : Fin m} (hp : W.position a = Y.position a)
    {i : Fin g.size} {j : Fin g'.size} (hi : g.labels a = .inr i)
    (hj : g'.labels a = .inr j) (he : φ (J.active.atom i) = ψ (J'.active.atom j)) :
    record J.names J.active.layout.q φ a = record J'.names J'.active.layout.q ψ a := by
  rw [recorded _ _ _ (J.names_eq hi),recorded _ _ _ (J'.names_eq hj),J.q_label hi,
    J'.q_label hj,← W.physical,← Y.physical,hp,he]

theorem quiet_record {φ : J.active.Index → ℝ} {ψ : J'.active.Index → ℝ}
    (hp : W.position = Y.position)
    (he : ∀ (a : Fin m) (i : Fin g.size) (j : Fin g'.size),
        g.labels a = .inr i → g'.labels a = .inr j →
        φ (J.active.atom i) = ψ (J'.active.atom j)) :
    record J.names J.active.layout.q φ = record J'.names J'.active.layout.q ψ := by
  funext a
  cases hi : g.labels a with
  | inl c =>
    have hj := (pinned_same J J' hp a c).mp hi
    simp only [record,Projection.names,hi,hj,Sum.map_inl,id_eq]
  | inr i =>
    cases hj : g'.labels a with
    | inl c =>
      exact (Sum.inr_ne_inl (hi.symm.trans ((pinned_same J J' hp a c).mpr hj))).elim
    | inr j =>
      exact record_eq J J' (congrFun hp _) hi hj (he a i j hi hj)

end
end SFM.LiveProgress.Reset.Projection
