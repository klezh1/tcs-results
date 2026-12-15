module

public import SFM.CenterUpdateForest

/-!
# The birth forecast on the original labels

All forecast edges have the short-edge price on every ordinary row
passing the drift test. An initial low-slab exclusion enforces the old
representative agreement even when the paid incumbent improves later.
-/

@[expose] public section
namespace SFM.CenterUpdate.Host.Epoch
open Finset FilterTail RestrictionAudit
open scoped Classical
noncomputable section

variable {s : Budget.Scale} {n : ℕ} {V L Ω : Type} [Fintype V] [Fintype L] [Fintype Ω]

theorem slab_count (E : Host.Epoch s n V L Ω) :
    (Fintype.card E.initial.Survivor : ℝ) ≤ 2 * s.p 31999680 := by
  refine (Nat.cast_le.mpr (Fintype.card_le_of_injective
    (fun z : E.initial.Survivor => (z.val : E.SlabIndex)) Subtype.val_injective)).trans ?_
  exact SlabLocal.Birth.slab_count s E.first.p E.first.p_range

theorem slab_budget (E : Host.Epoch s n V L Ω) : (Fintype.card E.initial.Survivor : ℝ) ≤ s.n := by
  rw [← s.unit]
  linarith only [E.slab_count,s.step_le (show (31999680:ℤ) < 32000000 by decide),s.nn 31999680]

namespace Standard
variable (g : Ground n) {E : Host.Epoch s n (Index g.size) L Ω} (U : E.Standard)

theorem size (z : E.initial.Survivor) : (U.birth.layout.region z).card ≤ slabSize s := by
  rw [U.birth.layout_region]
  exact Nat.cast_le.mp ((U.birth.region_bound z).trans (Nat.le_ceil _))

def forest := U.birth.forestEdges (fun i => (.inr (g.rep i) : Index n))

theorem count (z : E.initial.Survivor) : (U.forest g z).card ≤ slabSize s :=
  U.birth.forest_size _ z

variable (f : Ω → Finset (Fin n) → ℝ) (B : Ω → ℝ)

def forecast (o : Ω) := values (birthLabels g.labels U.birth.layout (U.size g)) (f o)

def loss := firstLoss (bits fun o => designated (f o)) (U.forest g) (U.forecast g f) B

theorem cap (T : E.Row)
    (hx : ∀ i, bits (fun o => designated (f o)) (.inr (g.rep i)) = T.visit.X (.inr i))
    (z : E.initial.Survivor) (e : Index n × Index n) (he : e ∈ U.forest g z) :
    Movement.gap (fun _ => True) (bits (fun o => designated (f o)) e.1)
      (bits (fun o => designated (f o)) e.2) T.ν.p ≤ edgeCap s :=
  U.birth.forest_cap _ T.visit T.fresh _ hx z e he

theorem agreement {o : Ω} (h : ¬U.loss g f B o) {U' : Finset (Fin n)} (hb : f o U' ≤ B o)
    {z : E.initial.Survivor} (hz : z ∈ below (U.forecast g f o) (f o U'))
    {x : Fin g.size} (hx : x ∈ U.birth.layout.region z) :
    Posterior.bit (designated (f o)) (g.rep x) =
      Posterior.bit (designated (f o)) (g.rep (U.birth.layout.rep x)) := by
  have ha : ∀ e ∈ U.forest g z,
      bits (fun a => designated (f a)) e.1 o = bits (fun a => designated (f a)) e.2 o :=
    fun e he => by
      by_contra hh
      exact h ⟨z,mem_univ _,e,he,((mem_filter.mp hz).2.trans_le hb),hh⟩
  have he := U.birth.forest_agrees (fun i => (.inr (g.rep i) : Index n)) z
    (fun j => bits (fun a => designated (f a)) j o) ha hx
  change decide (g.rep x ∈ designated (f o)) =
    decide (g.rep (U.birth.layout.rep x) ∈ designated (f o)) at he
  have hi : (g.rep x ∈ designated (f o)) ↔ g.rep (U.birth.layout.rep x) ∈ designated (f o) :=
    ⟨fun h' => of_decide_eq_true (he.symm.trans (decide_eq_true h')),
      fun h' => of_decide_eq_true (he.trans (decide_eq_true h'))⟩
  simp [Posterior.bit,hi]

end Standard
end
end SFM.CenterUpdate.Host.Epoch
