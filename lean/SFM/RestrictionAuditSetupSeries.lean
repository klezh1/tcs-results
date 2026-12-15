module

public import SFM.RestrictionAuditSetupCap
public import SFM.PriceTransportSeries

/-!
# Uniform catalogues for a saved series of mesh measurements

An installation may rely on earlier records. Its success guarantee
then asserts an implication from the correctness of that bank. Both
predicates belong to fixed finite families. The compiler need never
decide which table satisfies the antecedent.
-/

@[expose] public section
namespace SFM.RestrictionAudit.Setup
open Finset MeasuredSample PriceTransport Repair.Phases.Scores
open scoped Classical
noncomputable section

variable {α β γ ι Z : Type}

def implications (D A : Finset (Table β → Prop)) : Finset (Table β → Prop) :=
  (D ×ˢ A).image fun z f => z.1 f → z.2 f

theorem implication_mem {D A : Finset (Table β → Prop)} {Q P : Table β → Prop}
    (hq : Q ∈ D) (hp : P ∈ A) :
    (fun f => Q f → P f) ∈ implications D A :=
  mem_image.mpr ⟨(Q,P),mem_product.mpr ⟨hq,hp⟩,rfl⟩

variable [Fintype α] [DecidableEq α] [LinearOrder γ]
    (E : Finset (α ↪ γ)) (P K L R k J m b : ℕ)

def guarded (β ι : Type) [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
    (D : Finset (Table β → Prop)) :=
  stock (implications D (conjunction (bundles L R k (Fintype.card ι) β Model.targetOrder)))
    (costs (MarkStock.level E P K L R k J β ι Model.targetOrder) m b)

variable [Fintype β] [Fintype ι] [Fintype Z] [DecidableEq β] [DecidableEq ι]
    {A : Model α β γ ι Z} {N B : ℕ} {h : History β} {t : ℝ} {a : A.Series N t}
    (he : A.priority ∈ E) (hp : A.top ≤ P)
    (hk : Fintype.card (Signs Z) * (2 * 2^N) ≤ K)
    (hn : N ≤ m) (hb : B ≤ b) (ha : A.Saved N L R k t h a)

include he hp hk ha

theorem levels (i : Fin (N+1)) :
    (A.amounts N L J t a i,A.marks N L J t a i) ∈
      MarkStock.level E P K L R k J β ι Model.targetOrder := by
  refine model_level A E P K J he hp ?_ (ha.2 i).2
  rw [Fintype.card_prod,Fintype.card_fin]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
    (by decide : 0 < 2) (Nat.le_of_lt_succ i.isLt)))).trans hk

include hn hb

theorem pair_mem :
    A.pair N L J B t a ∈
      MarkStock.stock (MarkStock.level E P K L R k J β ι Model.targetOrder) m b :=
  MarkStock.absolute_mem _ A.rank A.radii A.fields t hn hb (levels E P K L R k J he hp hk ha)

theorem guarded_mem {D : Finset (Table β → Prop)} {Q : Table β → Prop} (hq : Q ∈ D) :
    encode (A.Saved N L R k t) (fun f y => Q f → A.Correct N L t f y) (A.cap N L J B t) a ∈
      guarded E P K L R k J m b β ι D := by
  refine encode_mem (implication_mem hq ?_) (charge_mem hn hb (levels E P K L R k J he hp hk ha))
  exact all_mem (fun (i : Fin (N+1)) f => (A.rows i t).Correct L f (a i))
    (fun i => model_correct A (ha.2 i).2)

omit ha in
theorem task {D : Finset (Table β → Prop)} {Q : Table β → Prop} (hq : Q ∈ D)
    {μ : SlabSlack.Law ℝ} {n q d : ℕ} {δ C : ℝ}
    (u : MeasuredSample.Mesh.Bin.Rate ι n L J C)
    (hv : ∀ t ∈ μ.support, ∃ v, Timed h q d (Ticket (A.Saved N L R k t)) v ∧
      ∀ f, IsSubmodular f → v f (miss (fun y => Q f → A.Correct N L t f y)) ≤ δ) :
    Task μ (A.Saved N L R k) (fun t f y => Q f → A.Correct N L t f y) (A.cap N L J B)
      (guarded E P K L R k J m b β ι D) h q d δ :=
  ⟨hv,fun _ _ _ _ hy => Model.Saved.measured hy u,
    fun _ _ _ _ hy => guarded_mem E P K L R k J m b he hp hk hn hb hy hq⟩

end
end SFM.RestrictionAudit.Setup
