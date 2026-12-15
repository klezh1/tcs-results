module

public import SFM.FiniteMenuRefresh
public import SFM.CenterUpdateMotion
public import SFM.CenterUpdateThresholds
public import SFM.RelativeGainMasks

/-!
# Physical folded scores for the active ground

A current atom is named from every birth coordinate that projects
to a member of it. The two fixed bits are kept as literal pins.
Expansion of a folded mask is exactly the address used by the pilot.
-/

@[expose] public section
namespace SFM.CenterUpdate.Host.Epoch.Projection
open Finset Budget RestrictionAudit Repair.Dyadic
open scoped Classical
noncomputable section

variable {L Ω γ : Type} [Fintype L] [Fintype Ω] [Fintype γ] [DecidableEq γ]
  {s : Scale} {n m H : ℕ} {E : Host.Epoch s n (Index m) L Ω}
  {R T : E.Row} {Z : Finset (Index m)}
  {W : E.Watch R T Z} {g : Ground m} (J : Projection W g)

def names : Labels (Fin m) J.active.Index :=
  fun a => Sum.map id J.active.atom (g.labels a)

theorem names_eq {a : Fin m} {i : Fin g.size} (h : g.labels a = .inr i) :
    J.names a = .inr (J.active.atom i) := by simp [names,h]

include J in
theorem available {a : Fin m} (ha : (.inr a : Index m) ∉ Z) :
    ∃ i, g.labels a = .inr i := by
  have he : g.origin (g.labels a) = .inr a :=
    J.single _ ha (by rw [J.naming.low];simp) (by rw [J.naming.high];simp) _ (J.same (.inr a))
  cases h : g.labels a with
  | inl b =>
    rw [h] at he
    exact (Sum.inl_ne_inr he).elim
  | inr i => exact ⟨i,rfl⟩

theorem q_label {a : Fin m} {i : Fin g.size} (h : g.labels a = .inr i) :
    J.active.layout.q (J.active.atom i) = W.current.q (.inr a) := by
  have hx : i ∈ J.active.members (J.active.atom i) := J.active.mem_atom.mpr rfl
  have he := J.same_angle a
  rw [h] at he
  exact (J.active.member_angle hx).symm.trans he.symm

theorem names_expand (U : Finset J.active.Index) :
    expand J.names U = expand g.labels (U.biUnion J.active.layout.A) := by
  ext i
  rw [mem_expand,mem_expand,names]
  cases g.labels i with
  | inl b => rfl
  | inr j =>
    change J.active.atom j ∈ U ↔ j ∈ U.biUnion J.active.members
    rw [mem_biUnion]
    constructor
    · exact fun h => ⟨_,h,J.active.mem_atom.mpr rfl⟩
    · exact fun ⟨i,hi,h⟩ => (J.active.mem_atom.mp h).symm ▸ hi

def track (φ : J.active.Index → ℝ)
    (hφ : ∀ i, |φ i| ≤ H * (unit (mesh s)/2))
    (ha : ∀ i, Repair.aligned 0 (unit (mesh s)/2) (φ i)) :
    FiniteMenu.PrimaryTrack (Fin m) J.active.Index (unit (mesh s)/2) (size (mesh s)) H where
  pos := W.position
  label := J.names
  q := J.active.layout.q
  φ := φ
  positive := half_pos (unit_pos _)
  pins := by
    intro a b h
    unfold names at h
    cases he : g.labels a with
    | inl c =>
      simp only [he,Sum.map_inl,id_eq,Sum.inl.injEq] at h
      subst c
      exact J.pin_pos he
    | inr i => simp [he] at h
  live := by
    intro a j h
    cases he : g.labels a with
    | inl c => simp [names,he] at h
    | inr i =>
      rw [J.names_eq he, Sum.inr.injEq] at h
      subst j
      rw [J.q_label he,← W.physical]
      ring
  range := by
    intro i
    refine ⟨J.active.layout.lo i,(J.active.layout.hi i).trans_eq ?_⟩
    rw [← size_unit (mesh s)]
    ring
  narrow := hφ
  lattice := by
    intro i
    refine ⟨⟨2*(W.position (g.rep (J.active.leader i)):ℤ),?_⟩,ha i⟩
    change W.current.q (.inr _) = _
    rw [← W.physical]
    push_cast
    ring

variable (φ : J.active.Index → ℝ)
    (hφ : ∀ i, |φ i| ≤ H * (unit (mesh s)/2))
    (ha : ∀ i, Repair.aligned 0 (unit (mesh s)/2) (φ i)) (ρ : Labels γ (Fin m))

omit [DecidableEq γ] in
theorem track_project :
    (J.track φ hφ ha).proj ρ = RelativeGain.Masks.project (compose ρ g.labels) J.active.layout.A := by
  funext U
  rw [FiniteMenu.PrimaryTrack.proj,RelativeGain.Masks.project,expand_compose]
  exact congrArg (expand ρ) (J.names_expand U)

theorem track_stock :
    (J.track φ hφ ha).stock ρ = Repair.primary J.active.layout.q φ
      (RelativeGain.Masks.project (compose ρ g.labels) J.active.layout.A) := by
  rw [FiniteMenu.PrimaryTrack.stock,J.track_project]
  rfl

end
end SFM.CenterUpdate.Host.Epoch.Projection
