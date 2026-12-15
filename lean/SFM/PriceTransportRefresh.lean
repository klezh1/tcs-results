module

public import SFM.PriceTransportRun
public import SFM.RestrictionAuditSetupSeries
public import SFM.MeasuredSampleAtlasBank
public import SFM.MeasuredSampleAtlasTests

/-!
# Paid installation after an update

Every trial first chooses its phase and pays only for the affected
addresses of that phase. In particular the number of possible phases
does not multiply the query budget. The older bank need only be paid
and need not have been calibrated on any input outside its good event.
-/

@[expose] public section
namespace SFM.PriceTransport.Model
open Finset Slab SlabSlack MeasuredSample RestrictionAudit Repair Repair.Phases.Scores
open MeasuredSample.Mesh.Bin
open scoped Classical
noncomputable section

variable {α β γ ι κ Z : Type} [Fintype α] [Fintype β] [Fintype ι] [Fintype κ] [Fintype Z]
    [DecidableEq α] [DecidableEq β] [DecidableEq ι] [DecidableEq κ] [LinearOrder γ]

def schedule (_A : Model α β γ ι Z) (B : Model α β γ κ Z) (U : Finset α)
    (d c : ℕ) (E : Finset (α ↪ γ)) (P K H m N L R k J B₀ r : ℕ) (C : ℝ)
    (μ : SlabSlack.Law ℝ) (a : B.Bank N) : Schedule β where
  m := m
  N := N
  L := L
  R := R
  k := k
  J := J
  B := B₀
  C := C
  q := perPhase α Z N U.card d c (maxSetup L R k (Rows.cardinal Z))
  b := perPhase α Z N U.card d c (maxSetupBits m L R k (Rows.cardinal Z))
  r := r
  δ := perPhase α Z N U.card d c (Rows.cardinal Z) * (m : ℝ)^(-C)
  μ := μ
  stock := Setup.guarded E P K L R k J N B₀ β ι (Setup.bank L R k H β)
  Q f := B.Accurate N L f a

variable {A : Model α β γ ι Z} {B : Model α β γ κ Z} {U : Finset α}
  {d c : ℕ} {E : Finset (α ↪ γ)} {P K H m N L R k J B₀ r : ℕ} {C : ℝ}
  {μ : SlabSlack.Law ℝ} {a : B.Bank N} {h : History β}
  (hm : B.Changes A U d) (hs : B.Banked N L R k h a) (hp : B.initialBook N ⊆ h.toFinset)
  (hc : A.step * (2^N : ℕ) ≤ 4*c) (u : Rate ι m L J C)
  (hR : 16 ≤ R) (hk : (L:ℝ)*C ≤ k)

include hm hs hp hc u hR hk

theorem Changes.trial {t : ℝ} (hl : 0 ≤ t) (hu : t ≤ 1) :
    ∃ v, Timed h (perPhase α Z N U.card d c (maxSetup L R k (Rows.cardinal Z)))
      (perPhase α Z N U.card d c (maxSetupBits m L R k (Rows.cardinal Z)))
      (Ticket (A.Saved N L R k t)) v ∧
      ∀ f, IsSubmodular f →
        v f (miss (fun y => B.Accurate N L f a → A.Correct N L t f y)) ≤
          perPhase α Z N U.card d c (Rows.cardinal Z) * (m : ℝ)^(-C) := by
  let l := extend h (A.phaseBook N t)
  have he : h ⊆ l := fun _ hh => mem_extend.mpr (Or.inr hh)
  have hr : ∀ n ≤ N, A.Ready n t l := by
    intro n hn
    obtain ⟨hv,ht⟩ := phase_ready (A := A) hl hu hn (extend_contains h (A.phaseBook N t))
    exact ⟨hv,ht⟩
  obtain ⟨v,hv,ha⟩ := hm.refreshBank hl hu (hs.mono he) hr u hR hk
  have hu' (G : ℕ) : B.phaseCharge A U N G t ≤ perPhase α Z N U.card d c G :=
    (Nat.le_add_left _ _).trans (hm.phase hl hu hc hp G)
  refine ⟨v,(timed_batch (A.phaseBook N t) hv).mono ?_ (hu' _), fun f hf => ?_⟩
  · rw [Nat.add_comm]
    exact hm.phase hl hu hc hp _
  · exact (ha f hf).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hu' _)) (by positivity))

theorem Changes.installation (he : A.priority ∈ E) (htop : A.top ≤ P)
    (hK : Fintype.card (Signs Z) * (2 * 2^N) ≤ K) (hH : Fintype.card κ ≤ H)
    (ht : Mesh.Phases μ A.fields N)
    (hsmall : perPhase α Z N U.card d c (Rows.cardinal Z) * (m : ℝ)^(-C) ≤ 1/4) :
    A.Installation (A.schedule B U d c E P K H m N L R k J B₀ r C μ a) h := by
  refine ⟨u,ht,hsmall,?_⟩
  exact Setup.task E P K L R k J N B₀ he htop hK le_rfl le_rfl (Setup.bank_mem hH hs)
    u (fun t ht' => hm.trial hs hp hc u hR hk (ht.range t ht').1.le (ht.range t ht').2)

omit hm hs hp hc u hR hk in
theorem sample_mem (he : A.priority ∈ E) (htop : A.top ≤ P)
    (hK : Fintype.card (Signs Z) * (2 * 2^N) ≤ K) {s : Setup.Stamp β}
    (hs : A.accepts (A.schedule B U d c E P K H m N L R k J B₀ r C μ a) h s) :
    A.sample (A.schedule B U d c E P K H m N L R k J B₀ r C μ a) s ∈
      MarkStock.stock (MarkStock.level E P K L R k J β ι targetOrder) N B₀ :=
  Setup.pair_mem E P K L R k J N B₀ he htop hK le_rfl le_rfl (unpack hs).2.1

end
end SFM.PriceTransport.Model
