module

public import SFM.CenterUpdateSignals
public import SFM.CenterUpdateReference

/-!
# Reindexing greedy prices and the original recorded field matrix
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Projection
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch
open scoped Classical
noncomputable section

theorem values_by_section {A B I : Type} (e : A ≃ B) (x : Option A) (y : Option B)
    (u : I → A → ℝ) (v : I → B → ℝ) (he : x.map e = y)
    (hv : ∀ i a, u i a = v i (e a)) (i : I) : x.elim 0 (u i) = y.elim 0 (v i) := by
  subst y
  cases x with
  | none => rfl
  | some a => exact hv i a

theorem greedy_by_section {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (e : A ≃ B) (r : A ↪ ℕ) (r' : B ↪ ℕ) (q : A → ℕ) (q' : B → ℕ)
    (f : Finset A → ℝ) (f' : Finset B → ℝ)
    (hr : ∀ a, r a = r' (e a)) (hq : ∀ a, q a = q' (e a))
    (hf : ∀ U, f U = f' (U.map e.toEmbedding)) (i : A) :
    SignBase.greedyOn (CountSort.sorted r q) f univ i =
      SignBase.greedyOn (CountSort.sorted r' q') f' univ (e i) := by
  have hs : (univ.filter fun j => CountSort.sorted r q j < CountSort.sorted r q i).map e.toEmbedding =
      univ.filter fun j => CountSort.sorted r' q' j < CountSort.sorted r' q' (e i) := by
    ext b
    obtain ⟨a,rfl⟩ := e.surjective b
    change e.toEmbedding a ∈ _ ↔ _
    rw [mem_map',mem_filter,mem_filter,CountSort.sorted_lt,CountSort.sorted_lt,hr,hr,hq,hq]
    simp
  rw [SignBase.greedyOn,SignBase.greedyOn,hf,hf,map_insert,hs]
  rfl

variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Budget.Scale} {n m : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T T' : E.Row} {Z Z' : Finset (Index m)}
    {W : E.Watch R T Z} {Y : E.Watch R T' Z'} {g g' : Ground m}
    (J : Projection W g) (J' : Projection Y g')
    (hZ : Z = Z') (hp : W.position = Y.position) (hg : g = g')

local notation "e₀" => atomEquiv J J' hZ hp

variable {k k' : E.SlotIndex} {d : ℕ}
    (D : Design W.current k n d) (D' : Design Y.current k' n d)
    (hb : ∀ j z i, (D.bank j).raw z i = (D'.bank j).raw z i) (ha : D.aux = D'.aux)

include hZ hp hg hb ha in
theorem birth_identity : J.values (D.both J.active) = J'.values (D'.both J'.active) := by
  funext x a
  exact values_by_section e₀ (J.destination a) (J'.destination a) _ _
    (target_identity J J' hZ hp a) (field_identity J J' hZ hp hg D D' hb ha) x

variable {k₀ k₁ : E.SlotIndex} (A : Design W.current k₀ n (mesh s))
    (B : Design Y.current k₁ n (mesh s)) (ρ : Labels (Fin n) (Fin m))

include hg in
theorem reference_identity (f : Finset (Fin n) → ℝ) (i : J.active.Index) :
    (J.model A ρ).reference f i = (J'.model B ρ).reference f (e₀ i) :=
  greedy_by_section e₀ (J.model A ρ).rank (J'.model B ρ).rank J.position J'.position _ _
    (fun a => congrArg J.naming.embedding (delegate_identity J J' hZ hp hg a))
    (position_identity J J' hZ hp) (model_table_atomEquiv J J' hZ hp A B ρ f) i

end
end SFM.LiveProgress.Reset.Projection
