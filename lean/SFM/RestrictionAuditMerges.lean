module

public import SFM.RestrictionAuditStable
public import SFM.RestrictionAuditTrace
public import SFM.FilterRegion

/-!
# Charging the actual conditional moves in the ambient graph

Each slot is a public decision point with its pre-merge state. The
checkpoint is taken immediately after refreshing the cover at the last
merge, even on an expiring path. It may precede the final transcript.
No posterior stability at the subsequent exit is required.
-/

@[expose] public section
namespace SFM.RestrictionAudit

open Finset Movement Resample FilterEpoch Budget
open scoped Classical
noncomputable section

variable {n : ℕ} {Ω L J K T : Type} [Fintype Ω] [Fintype J] [Fintype L] [Fintype K]
    {g : Ground n} {μ : Law Ω} {X : L → Ω → Bool} {Y : Ω → Finset (Fin n)}
    {s : Scale} {lost : Ω → Prop}

def atView (μ : Law Ω) (τ : Ω → T) {a : Ω} (ha : 0 < μ.p a) : Law Ω :=
  ⟨kernel μ τ a, kernel_nonneg μ τ a, kernel_total μ τ ha⟩

/-- Actual decisions at a public slot. Inactive slots contribute nothing.
The trace is updated via Ground.Trace.add as each merge is accepted. -/
structure MergeLog (μ : Law Ω) (g : Ground n) (Y : Ω → Finset (Fin n))
    (J T : Type) [Fintype J] (s : Scale) where
  slot : SFM.Epoch.Selections Ω J T
  before : J → Epoch g Ω
  move : ∀ j, Ground.Move (before j).live
  admitted : ∀ j a, ∀ ha : 0 < μ.p a, slot.active j a →
    (before j).admitted (atView μ (slot.view j) ha) s
  cheap : ∀ j a, ∀ ha : 0 < μ.p a, slot.active j a →
    (before j).Cheap Y (move j) (atView μ (slot.view j) ha) s
  checkpoint : Ω → Epoch g Ω
  seen : Ω → Law Ω
  valid : ∀ a, 0 < μ.p a → (checkpoint a).Valid Y (seen a).p
  trace : ∀ a, 0 < μ.p a →
    Ground.Trace (fun j => (move j).edge) (checkpoint a).live (chosen slot a)

namespace MergeLog

variable (M : MergeLog μ g Y J T s)
    (e : Index g.size ↪ L)
    (A : Cover μ X K T lost)

def pair (j : J) := (e (M.move j).edge.1, e (M.move j).edge.2)

def lab (a : Ω) := (M.checkpoint a).live.ambient e

/-- The usual exception criterion is tested at the checkpoint. The
cover can only grow between the checkpoint and the final snapshot. -/
def Refreshed := ∀ a, 0 < μ.p a → ∀ i j : Index g.size, i ≠ j →
    (M.checkpoint a).joint Y (M.seen a) i j < born μ X (e i, e j) / 2 →
      e i ∈ A.vertices a ∨ e j ∈ A.vertices a

omit [Fintype K] [Fintype L] in
theorem ordinary_pair (i j : Index g.size) (hx : ∀ k, X (e k) = bits (Epoch.birth g Y) k) :
    born μ X (e i, e j) = distance μ Y (g.origin i) (g.origin j) := by
  rw [← Epoch.birth_distance (g := g) Y μ i j]
  unfold born FilterEpoch.split distance
  rw [hx, hx]

omit [Fintype K] [Fintype L] in
theorem eligibility (hx : ∀ i, X (e i) = bits (Epoch.birth g Y) i)
    (j : J) (a : Ω) (ha : 0 < μ.p a) (hj : M.slot.active j a) :
    let p := kernel μ (M.slot.view j) a
    let G := (M.before j).keep
    let z := prob p G
    0 < z ∧ gap G (X (M.pair e j).1) (X (M.pair e j).2) p / z ≤ FilterEpoch.floor s := by
  have h := M.admitted j a ha hj
  simp only [pair, hx]
  exact ⟨(M.before j).retained_pos _ s h, (M.cheap j a ha hj).le⟩

omit [Fintype L] in
theorem covered (hx : ∀ i, X (e i) = bits (Epoch.birth g Y) i)
    (hb : g.Separated (distance μ Y) (s.p (-32000032))) (hr : M.Refreshed e A)
    (a : Ω) (ha : 0 < μ.p a) :
    ∀ i j, i ≠ j → M.lab e a i = M.lab e a j →
      i ∈ A.vertices a ∨ j ∈ A.vertices a := by
  refine (M.checkpoint a).live.ambient_covered e _ ?_
  intro i j hn he
  apply hr a ha i j hn
  rw [(M.checkpoint a).joint_zero Y (M.seen a) (M.valid a ha) (fun _ h => h) he,
    ordinary_pair e i j hx]
  exact half_pos ((s.positive _).trans_le (hb i j hn))

/-- The accounting object for the ambient journal. In particular its
edge identifiers, terminal labels and support tests are computed from
the actual local moves. -/
def merges (hx : ∀ i, X (e i) = bits (Epoch.birth g Y) i)
    (hb : g.Separated (distance μ Y) (s.p (-32000032))) (hr : M.Refreshed e A) :
    Merges A J s where
  slot := M.slot
  edge := M.pair e
  keep j := (M.before j).keep
  threshold := M.eligibility e hx
  distinct j := fun he => (M.move j).edge_distinct (e.injective he)
  fresh a ha := (M.trace a ha).lifted_fresh e
  label := M.lab e
  identified a ha j hj :=
    (M.trace a ha).lifted_identified e j (mem_filter.mpr ⟨mem_univ j, hj⟩)
  covered := M.covered e A hx hb hr

omit [Fintype L] in
theorem erased (hx : ∀ i, X (e i) = bits (Epoch.birth g Y) i)
    (hb : g.Separated (distance μ Y) (s.p (-32000032))) (hr : M.Refreshed e A)
    (j : J) (a : Ω) :
    (M.merges e A hx hb hr).erased j a ↔
      (M.before j).keep a ∧ ¬((M.before j).next Y (M.move j)).keep a := by
  simp only [Merges.erased, merges, joint, FilterEpoch.split, pair, hx]
  exact ((M.before j).erased Y (M.move j) a).symm

end MergeLog

def Ground.embedding (g : Ground n) : Index g.size ↪ Index n :=
  ⟨g.origin, g.origin_injective⟩

omit [Fintype Ω] in
theorem Ground.embedding_bit (g : Ground n) (Y : Ω → Finset (Fin n)) (i : Index g.size) :
    bits Y (g.embedding i) = bits (Epoch.birth g Y) i :=
  funext fun a => (Epoch.birth_bit (g := g) Y i a).symm

end
end SFM.RestrictionAudit
