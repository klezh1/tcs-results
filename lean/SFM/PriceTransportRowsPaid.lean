module

public import SFM.PriceTransportRows

/-!
# Calibrating and drawing from the measured rows

The measured mask addresses and the calibration records are distinct
parts of the installation. The former can come from any repaired
history. The latter are tickets with an explicit probability of
being inaccurate, and can also be updated by replacing only changed
rows. A single draw requires only one row and one of its counts.
-/

@[expose] public section
namespace SFM.PriceTransport.Rows
open Finset MeasuredSample Repair Repair.Phases Repair.Phases.Scores
open MeasuredSample.Mesh MeasuredSample.Mesh.Bin
open scoped Classical
noncomputable section

variable {α ι β δ Z : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    [Fintype Z] [LinearOrder β] [LinearOrder δ]
    {τ : ℕ → Type} [∀ b, Fintype (τ b)] [∀ b, DecidableEq (τ b)]
    (A : Rows α ι β δ Z τ) {n L R k J : ℕ} {C : ℝ}
    {h : History α} {a : Bundle.Records τ} {f : Table α}

def Stored (L R k : ℕ) := Bundle.Stored A.names A.row L R k
def Correct (L : ℕ) := Bundle.Correct A.names A.row L
def bill (a : Bundle.Records τ) (L J : ℕ) := Bundle.bill A.names A.row a L J
def draw (a : Bundle.Records τ) (L J : ℕ) := Bundle.draw A.names A.row A.emb a L J

theorem size : A.names.card ≤ Fintype.card ι := card_image_le.trans_eq card_univ

theorem inhabits (b) (hb : b ∈ A.names) : Nonempty (τ b) := by
  obtain ⟨i,_,hi⟩ := mem_image.mp hb
  obtain ⟨j,_⟩ := (A.bins b i).mpr hi
  exact ⟨j⟩

theorem rate (u : Rate ι n L J C) (b) (_hb : b ∈ A.names) : Rate (τ b) n L J C :=
  { u with size := (Nat.succ_le_succ (Fintype.card_le_of_embedding (A.emb b))).trans u.size }

theorem journal (hp : Monotone A.scores.plain)
    (hn : A.scores.Covers A.proj A.phase h.toFinset) (b) (hb : b ∈ A.names) :
    (A.row b).Journal h (A.scores.pos ∘ A.emb b) :=
  scores_journal A.sub _ _ _ (A.bins b) hp hn (Classical.choice (A.inhabits b hb))

variable (u : Rate ι n L J C) (hb : A.scores.Balanced)
    (hl : 0 ≤ A.phase) (hu : A.phase ≤ 1)

include hb hl hu

theorem count_bound (b) (_h : b ∈ A.names) :
    (occupied (A.row b).key).card ≤ cardinal Z :=
  scores_occupied (A.bins b) hb hl hu

include u

theorem install (hR : 16 ≤ R) (hk : (L : ℝ)*C ≤ k) :
    ∃ v, Timed h (A.names.card * maxSetup L R k (cardinal Z))
      (A.names.card * maxSetupBits n L R k (cardinal Z)) (Ticket (A.Stored L R k)) v ∧
      ∀ f, IsSubmodular f → v f (miss (A.Correct L f)) ≤
        A.names.card * (cardinal Z * (n : ℝ)^(-C)) :=
  Bundle.install (A.rate u) (A.count_bound hb hl hu) hR hk

variable (hp : Monotone A.scores.plain)
    (hn : A.scores.Covers A.proj A.phase h.toFinset)
    (hs : A.Stored L R k h a) (hf : IsSubmodular f) (ha : A.Correct L f a)

include hp

include hn hs in
theorem paid :
    Piece h (maxCalls L J) (A.bill a L J) (A.draw a L J) :=
  Bundle.paid (A.rate u) (A.count_bound hb hl hu) A.emb hs (A.journal hp hn)

include hn hs in
theorem timed :
    Timed h (maxCalls L J) (maxBits n L J (cardinal Z) + A.names.card)
      (discrete α (Bucket.Mark ι)) (A.draw a L J) :=
  Bundle.timed (A.rate u) (A.count_bound hb hl hu) A.emb hs (A.journal hp hn)

include hf ha

include hn hs in
theorem accuracy :
    (∑ i, |Travel.group A.rep (A.arranged f) i -
      A.draw a L J f (Bucket.value (A.bill a L J f) i)|) ≤
      (n : ℝ)^(-C) * A.bill a L J f := by
  have h' := Bundle.error (A.rate u) (A.count_bound hb hl hu) A.emb hs
    (A.journal hp hn) hf ha
  simp_rw [A.grouped hp hb f] at h'
  exact h'

theorem bound :
    A.bill a L J f ≤ maxFactor L J (cardinal Z) *
      (Travel.mass A.rep (A.arranged f) + CountSort.energy A.masks (A.table f) (A.base f)) := by
  refine (Bundle.bound (A.rate u) (A.count_bound hb hl hu) hf ha
    (fun b => A.scores.restrictMasks A.phase (A.emb b))
    (fun b _ => A.scores.restrict_count_eq A.phase (A.emb b))
    (fun b _ => labels_respect A.priority A.radii A.width hb hl (A.emb b))
    (fun b _ => labels_concentrated A.priority A.radii A.width hb hl (A.emb b))).trans ?_
  rw [A.mass hp hb]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (A.energy hp hf)) (maxFactor_nonneg _ _ _)

end
end SFM.PriceTransport.Rows
