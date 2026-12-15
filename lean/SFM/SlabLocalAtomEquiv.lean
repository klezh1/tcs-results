module

public import SFM.FrozenBankQuiet

/-!
# Matching active atoms during a quiet interval

The set of labels in the reset zero class of the atom's mark is a stable
identifier. Exposed labels use the projection to their reset class.
Unexposed labels have the same marked representative in both layouts.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Projection
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch
open scoped Classical
noncomputable section

variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Budget.Scale} {n m : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T T' : E.Row} {Z Z' : Finset (Index m)}
    {W : E.Watch R T Z} {Y : E.Watch R T' Z'} {g g' : Ground m}
    (J : Projection W g) (J' : Projection Y g')
    (hZ : Z = Z') (hp : W.position = Y.position)

def atomCode (i : J.active.Index) := R.visit.zeroClass (J.active.mark i)

theorem atomCode_injective : Function.Injective (atomCode J) := by
  intro i j he
  apply J.active.leader_injective
  by_contra hn
  apply J.active.apart _ _ hn
  apply (W.current.gap_zero _ _).mpr
  apply R.visit.mem_class.mp
  change J.active.mark j ∈ atomCode J i
  rw [he]
  exact R.visit.self_mem _

include hZ in
theorem atomCode_agrees {a : Fin m} {i : Fin g.size} {i' : Fin g'.size}
    (hi : g.labels a = .inr i) (hi' : g'.labels a = .inr i') :
    atomCode J (J.active.atom i) = atomCode J' (J'.active.atom i') := by
  subst Z'
  unfold atomCode
  by_cases ha : a ∈ Y.moved
  · exact (R.visit.same_class (exposed_rep J ha hi)).symm.trans
      (R.visit.same_class (exposed_rep J' ha hi'))
  rw [stable_mark J J' (Subset.refl _) ha hi hi']

include hZ hp in
theorem atomCode_exists (i : J.active.Index) :
    ∃ i' : J'.active.Index, atomCode J i = atomCode J' i' := by
  have ha := g.valid (J.active.leader i)
  cases ha' : g'.labels (g.rep (J.active.leader i)) with
  | inl b =>
    have hb := (pinned_same J J' hp _ _).mpr ha'
    cases ha.symm.trans hb
  | inr j =>
    refine ⟨J'.active.atom j,?_⟩
    have he := atomCode_agrees J J' hZ ha ha'
    rwa [J.active.mem_atom.mp (J.active.inside i)] at he

def atomEquiv : J.active.Index ≃ J'.active.Index where
  toFun i := (atomCode_exists J J' hZ hp i).choose
  invFun j := (atomCode_exists J' J hZ.symm hp.symm j).choose
  left_inv i := atomCode_injective J
    ((atomCode_exists J J' hZ hp i).choose_spec.trans
      (atomCode_exists J' J hZ.symm hp.symm _).choose_spec).symm
  right_inv j := atomCode_injective J'
    ((atomCode_exists J' J hZ.symm hp.symm j).choose_spec.trans
      (atomCode_exists J J' hZ hp _).choose_spec).symm

theorem raw_atomEquiv (i : J.active.Index) :
    R.visit.raw (J.active.mark i) (J'.active.mark (atomEquiv J J' hZ hp i)) = 0 := by
  apply R.visit.mem_class.mp
  change _ ∈ atomCode J i
  rw [(atomCode_exists J J' hZ hp i).choose_spec]
  exact R.visit.self_mem _

theorem apply_atomEquiv {a : Fin m} {i : Fin g.size} {i' : Fin g'.size}
    (hi : g.labels a = .inr i) (hi' : g'.labels a = .inr i') :
    atomEquiv J J' hZ hp (J.active.atom i) = J'.active.atom i' :=
  atomCode_injective J' ((atomCode_exists J J' hZ hp _).choose_spec.symm.trans
    (atomCode_agrees J J' hZ hi hi'))

end
end SFM.LiveProgress.Reset.Projection
