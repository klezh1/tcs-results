module
public import SFM.CenterUpdateCommonStrip
public import SFM.BaseFieldSparseBudget
public import SFM.RepairPortEnergy
public import SFM.SparseDesignWords

/-!
# The stored alarm uses only common coordinates

The tied local greedy order agrees with the scan of the ambient window.
Transporting this scan, the slot energy, and the width gives equality
for the old alarm, independently of the fresh support and its tickets.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Projection
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch
open Sparse Sparse.Parity
open scoped Classical
noncomputable section

private theorem mapped_coordinate {α γ β : Type} [DecidableEq α] [DecidableEq β]
    (A : γ → Finset α) (e : β ↪ γ) (t : γ → β) (ht : ∀ i, t (e i) = i)
    (P : Finset α) (f : Finset α → ℝ) (l : List β) (i : β) :
    PriceTransport.Pass.coordinate (A ∘ e) P id f l i =
    PriceTransport.Pass.coordinate A P t f (l.map e) i := by
  unfold PriceTransport.Pass.coordinate
  induction l generalizing P with
  | nil => rfl
  | cons b l ih =>
    simp only [List.map_cons,Interleave.scan,Interleave.price,Function.comp_apply,id_eq,ht]
    exact congrArg (_ + ·) (ih (P ∪ A (e b)))

theorem sparse_price {α γ σ : Type} [Fintype α] [Fintype γ] [DecidableEq α] [DecidableEq γ]
    (D : Slab.Layout α γ σ) {M : ℕ} (h : ℝ) (p : Fin 2) (w : Rows M)
    (f : Finset α → ℝ) (i : Region h p w D.q) :
    greedyBase D.A h p w D.q D.order f i = FilterPilot.price D i f i := by
  have ht (x : Region h p w D.q) : FilterPilot.assign i (labels h p w D.q x) = x := by
    apply Subtype.ext
    exact FilterPilot.assign_val D i ((FilterPilot.mem_block D _).mpr x.property)
  rw [greedyBase,mapped_coordinate D.A (labels h p w D.q) _ ht,sequence_map]
  rfl

variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Budget.Scale} {n m : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T R' T' : E.Row} {Z Z' : Finset (Index m)}
    {W : E.Watch R T Z} {Y : E.Watch R' T' Z'} {g g' : Ground m}
    {J : Projection W g} {J' : Projection Y g'}
    {d : ℕ} {k k' : E.SlotIndex}
    {D : Design W.current k n d} {D' : Design Y.current k' n d}

theorem Clean.common_bill (h : ℝ) (p : Fin 2) (w : Rows (n^2))
    (C : Clean J J' (BaseField.Windows.lo h (number p w) - h/4)
      (BaseField.Windows.hi h (number p w) + h/4))
    (ρ : Labels (Fin n) (Fin m)) (f : Finset (Fin n) → ℝ)
    (fixed : C.Fixed D D') (N : ℕ) (a δ u : ℝ) {m₀ m₁ : ℕ}
    (t : Fin m₀) (t' : Fin m₁) (ht : t.val = t'.val) :
    Sparse.Board.storedBill s h p w J.active.layout.q
      (Competitor.table J.active.layout.A (table (compose ρ g.labels) f))
      (greedyBase J.active.layout.A h p w J.active.layout.q J.active.layout.order
        (table (compose ρ g.labels) f)) (D.both J.active) N a δ u t =
    Sparse.Board.storedBill s h p w J'.active.layout.q
      (Competitor.table J'.active.layout.A (table (compose ρ g'.labels) f))
      (greedyBase J'.active.layout.A h p w J'.active.layout.q J'.active.layout.order
        (table (compose ρ g'.labels) f)) (D'.both J'.active) N a δ u t' := by
  rw [Sparse.Board.storedBill,Sparse.Board.storedBill]
  split
  · rw [shiftBill,shiftBill]
    apply congrArg (u * ·)
    apply Repair.Port.slot_eq (C.regionEquiv h (number p w))
    · exact C.minor_eq h (number p w) ρ f
    · intro x
      rw [sparse_price J.active.layout,sparse_price J'.active.layout]
      exact C.price_eq h (number p w) ρ f _ _ x
    · exact C.q_eq
    · intro l x
      unfold adjusted
      exact congrArg₂ (· + ·) (C.signed_eq D D' fixed x l)
        (by rw [BaseField.Slots.first,BaseField.Slots.first,ht])
  · rfl

theorem CommonStrip.missed_eq {j : Design.Entries (Index m) E.SlotIndex n}
    {i : D.Groups j} {i' : D'.Groups j} {w : Rows (n^2)}
    (p : CommonStrip J J' D D' j i i' w)
    (ρ : Labels (Fin n) (Fin m)) (f : Finset (Fin n) → ℝ) (b : ℕ)
    {β β' : Type} [LinearOrder β] [LinearOrder β']
    {r : Fin g.size ↪ β} {r' : Fin g'.size ↪ β'}
    (A : Frame J.active.layout r (Design.scale J.active k) Ω)
    (A' : Frame J'.active.layout r' (Design.scale J'.active k') Ω)
    (o : Ω) (hA : (A.V o).f = table (compose ρ g.labels) f)
    (hA' : (A'.V o).f = table (compose ρ g'.labels) f)
    (a : D.Word j i) (a' : D'.Word j i') (ha : ∀ l, (a l).val = (a' l).val) :
    D.missed J.active A j i w b o a = D'.missed J'.active A' j i' w b o a' := by
  unfold Design.missed Design.localBase Sparse.oracle Sparse.Stored.missing
  rw [hA,hA',← p.height,← p.parity]
  rw [p.clean.local_width _ _ _ ρ f _ _ (p.clean.signed_eq D D' p.fixed)]
  refine prod_congr rfl fun l _ => ?_
  rw [Sparse.Stored.miss,Sparse.Stored.miss,
    p.clean.common_bill _ _ _ ρ f p.fixed _ _ _ _ _ _ (ha l)]

end
end SFM.LiveProgress.Reset.Projection
