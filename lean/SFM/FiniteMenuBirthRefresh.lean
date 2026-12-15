module

public import SFM.FiniteMenuBirthTrack

/-!
# Refreshing physical masks between two watches

The active ground and its quotient may change entirely. To preserve all
clean tests one only needs equality of the angle at unchanged coordinates.
This statement makes no identification between the two quotient types.
-/

@[expose] public section
namespace SFM.CenterUpdate.Host.Epoch.Projection
open Finset Budget RestrictionAudit Repair.Dyadic RelativeGain
open scoped Classical
noncomputable section

variable {L Ω γ : Type} [Fintype L] [Fintype Ω] [Fintype γ] [DecidableEq γ]
  {s : Scale} {n m H : ℕ} {E : Host.Epoch s n (Index m) L Ω}
  {R T R' T' : E.Row} {Z Z' : Finset (Index m)}
  {W : E.Watch R T Z} {Y : E.Watch R' T' Z'} {g g' : Ground m}
  (J : Projection W g) (J' : Projection Y g') (ρ : Labels γ (Fin m))
  (φ : J.active.Index → ℝ) (ψ : J'.active.Index → ℝ)

def Unmoved :=
  ∀ a ∉ Y.moved, ∀ i j, g.labels a = .inr i → g'.labels a = .inr j →
    φ (J.active.atom i) = ψ (J'.active.atom j)

variable (hφ : ∀ i, |φ i| ≤ H * (unit (mesh s)/2))
    (aφ : ∀ i, Repair.aligned 0 (unit (mesh s)/2) (φ i))
    (hψ : ∀ i, |ψ i| ≤ H * (unit (mesh s)/2))
    (aψ : ∀ i, Repair.aligned 0 (unit (mesh s)/2) (ψ i))

theorem track_unchanged (hZ : Z ⊆ Z') (he : Unmoved J J' φ ψ)
    (a : Fin m) (ha : a ∉ Y.moved) (b : Bool) (t : ℝ) :
    (J.track φ hφ aφ).yes b t a ↔ (J'.track ψ hψ aψ).yes b t a := by
  obtain ⟨hp,_,_,h⟩ := W.unexposed Y hZ ha
  obtain ⟨i,hi⟩ := J.available (fun hm => h (hZ hm))
  obtain ⟨j,hj⟩ := J'.available h
  have hq : J.active.layout.q (J.active.atom i) = J'.active.layout.q (J'.active.atom j) := by
    rw [J.q_label hi,J'.q_label hj,← W.physical, ← Y.physical,hp]
  change ((J.names a).elim _ _ : Prop) ↔ ((J'.names a).elim _ _ : Prop)
  rw [J.names_eq hi,J'.names_eq hj,Sum.elim_inr,Sum.elim_inr]
  change t ≤ (if b then J.active.layout.q + φ else J.active.layout.q - φ) (J.active.atom i) ↔
      t ≤ (if b then J'.active.layout.q + ψ else J'.active.layout.q - ψ) (J'.active.atom j)
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte, Pi.add_apply, Pi.sub_apply,
    hq, he a ha i j hi hj]

include hφ aφ hψ aψ in
theorem track_refresh (hh : 0 < H) (hZ : Z ⊆ Z') (he : Unmoved J J' φ ψ)
    {l : List (Finset γ)}
    (hp : Repair.primary J.active.layout.q φ
      (Masks.project (compose ρ g.labels) J.active.layout.A) ⊆ l.toFinset) :
    (Repair.fresh l (Repair.primary J'.active.layout.q ψ
      (Masks.project (compose ρ g'.labels) J'.active.layout.A))).length ≤
      4*(Z'.card*(2*Repair.jumpCap s+2*H+1)) + 1 := by
  let x : Repair.Layout (Fin m) Unit := ⟨W.position,fun _ => ()⟩
  let y : Repair.Layout (Fin m) Unit := ⟨Y.position,fun _ => ()⟩
  obtain ⟨a,b,hm⟩ := W.motion Y hZ (x := x) (y := y) rfl rfl
    (fun _ _ => rfl) (A := 0) (B := 0) (C := 0) (D := 0)
  rw [← J.track_stock φ hφ aφ] at hp
  rw [← J'.track_stock ψ hψ aψ]
  exact (J'.track ψ hψ aψ).refresh (J.track φ hφ aφ) ρ hh rfl rfl hm
    (J.track_unchanged J' φ ψ hφ aφ hψ aψ hZ he) hp

theorem track_short (l : List (Finset γ)) :
    (Repair.fresh l (Repair.primary J.active.layout.q φ
      (Masks.project (compose ρ g.labels) J.active.layout.A))).length ≤ 8*m+1 := by
  have hi := Fintype.card_le_of_injective J.active.leader J.active.leader_injective
  rw [Fintype.card_fin] at hi
  have h : (Repair.scorePairs J.active.layout.q φ).card ≤ m :=
    card_image_le.trans ((card_univ).le.trans (hi.trans g.size_le))
  exact (Repair.fresh_card _ _).trans ((Repair.primary_card _ _ _).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _))

end
end SFM.CenterUpdate.Host.Epoch.Projection
