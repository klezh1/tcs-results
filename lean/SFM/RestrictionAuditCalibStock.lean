module

public import SFM.RestrictionAuditCalib
public import SFM.PriceTransportTicket
public import SFM.MeasuredSampleBin

/-!
# A paid ticket for the stored calibration

Every projection uses the same finite record list. Even an impossible
transcript can emit only a paid local form in that list. The actual
measurement distribution is recovered by reading the stored record.
-/

@[expose] public section
namespace SFM.RestrictionAudit.Calib
open Finset Kernels FiniteMenu FiniteMenu.Simulation MeasuredSample PriceTransport
open scoped Classical
noncomputable section

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {h : History α} (φ : Finset β → Finset α) (L R k : ℕ)

def valid (l : History α) (c : Record β) :=
  Ready φ (some (φ ∅)) l c ∧ c ∈ stock β L R k

def records : Goal α (Record β) :=
  fun f => run β L R k (localTable φ (some (φ ∅)) f)

theorem timed :
    Timed h (setupCost L R k) (calibBits (Fintype.card β) L R k)
      (Ticket (valid φ L R k)) (records φ L R k) := by
  let A := plan β L R k
  apply Timed.ask (φ ∅)
  refine ⟨projections (Finset α) (FiniteMenu.forms (menu A.F)), fun G hG t ht => ?_⟩
  let e := Projected.of_subset (menu A.F) φ (some (φ ∅)) hG
  have hk : ∀ a ∈ ([] : History β), φ a ∈ t := by simp
  have ho : (offset (some (φ ∅))).Supported t := offset_paid (ht List.mem_cons_self)
  refine ⟨fun r => e.policy hk ho (A.strategy (e.decode [] r)), fun r => ?_, fun f _ g => ?_⟩
  · have hs := replyForms_attach (fun a : (scalar β).Code => a) A.strategy
      (e.decode [] r) (A.safe _)
    apply e.safe hk ho _ hs
    intro l u hl hu a ha w hw
    have hready : Ready φ (some (φ ∅)) u a := ⟨l, ⟨hl,hu⟩,ha.1⟩
    exact ⟨hready.mono hw,ha.2⟩
  · refine (e.policy_payoff f g hk ho (A.strategy (e.decode [] (observe G f t)))).trans ?_
    rw [e.decode_eq hk ho]
    rfl

variable {ι γ δ : Type} [Fintype ι] [DecidableEq ι]
    (p : MeasuredSample.Mesh.Bin α ι γ δ) (d : ℕ)

theorem ticket :
    ∃ v : Goal α (Record (Option ι)),
      Timed h (setupCost L R k) (calibBits (Fintype.card ι + 1) L R k)
        (Ticket (fun l a => Ready (p.route d) (some (p.route d ∅)) l a ∧
          a ∈ stock (Option ι) L R k)) v ∧
      ∀ f, IsSubmodular f → ∀ g : ℝ → ℝ,
        v f (fun a => g (p.stored d a f)) = p.calibration d L R k f g := by
  refine ⟨records (p.route d) L R k, ?_, fun f hf g => ?_⟩
  · have ht := timed (h := h) (p.route d) L R k
    rw [Fintype.card_option] at ht
    exact ht
  · exact read _ L R k (p.route_sub d f hf) g

end
end SFM.RestrictionAudit.Calib
