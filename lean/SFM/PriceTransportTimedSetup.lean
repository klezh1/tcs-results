module

public import SFM.PriceTransportTimedPilot

/-!
# Total ratio bill of the difference pilot with repeated trials

The cost per trial depends only on the number of labels and levels.
The final draw is paid once, independently of the number of trials.
-/

@[expose] public section
namespace SFM.PriceTransport
open Finset MeasuredSample
open scoped Classical
noncomputable section

namespace Selection
variable {J α β : Type} (μ : SlabSlack.Law J) (c : J → Table α → ℝ)
variable [Fintype α] [DecidableEq α] (reads : J → History α) {h : History α}
    {D : Decoder α β} {q d p : ℕ} (v : J → Goal α β)
    (hm : ∀ j ∈ μ.support, Measured (reads j) (c j))
    (hd : ∀ j ∈ μ.support, (reads j).length = d)
    (hv : ∀ j ∈ μ.support, ∀ l : History α, h ⊆ l → reads j ⊆ l → Timed l q p D (v j))

include hm hd hv

theorem timed_run (n : ℕ) (a : J) (ha : a ∈ μ.support)
    (l : History α) (hl : h ⊆ l) (hr : reads a ⊆ l) :
    Timed l (q + n*d) (p + n*μ.support.card) D (fun f g => run μ c n a f (fun j => v j f g)) := by
  induction n generalizing a l with
  | zero =>
    simp only [zero_mul, Nat.add_zero]
    exact hv a ha l hl hr
  | succ n ih =>
    simp only [Nat.succ_mul, ← Nat.add_assoc]
    refine Choice.timed_rounded μ (v := fun b f g =>
      run μ c n (if c b f ≤ c a f then b else a) f (fun j => v j f g)) ?_
    intro b hb
    rw [← hd b hb]
    refine timed_read (reads b) ?_
    rw [hd b hb]
    have hl' : h ⊆ reads b ++ l := fun {_} hq => List.mem_append.mpr (Or.inr (hl hq))
    have hr' : reads a ⊆ reads b ++ l := fun {_} hq => List.mem_append.mpr (Or.inr (hr hq))
    have hb' := List.subset_append_left (reads b) l
    have hp := ((hm b hb).mono hb').le ((hm a ha).mono hr')
    refine (Timed.branch hp (ih b hb _ hl' hb') (ih a ha _ hl' hr')).congr ?_
    intro f _ g
    split <;> rfl

theorem timed (n : ℕ) :
    Timed h (q + (n+1)*d) (p + (n+1)*μ.support.card) D (fun f g => best μ c n f (fun j => v j f g)) := by
  simp only [Nat.succ_mul, ← Nat.add_assoc]
  refine Choice.timed_rounded μ (v := fun a f g => run μ c n a f (fun j => v j f g)) ?_
  intro a ha
  rw [← hd a ha]
  refine timed_read (reads a) ?_
  apply (timed_run μ c reads v hm hd hv n a ha _ (List.subset_append_right _ _)
    (List.subset_append_left _ _)).mono
  · rw [hd a ha]
  · exact le_rfl

end Selection

namespace Board
variable {α β ι T I : Type} [DecidableEq α] (A : ι → Finset α) (P : Finset α)
    (u v : List ι) [Fintype T] {D : T → T → ℝ} {L : ℕ}
    (g : Fields T D L) (tile : ι → T)

def signals (T : Type) [Fintype T] (L r : ℕ) :=
  (r+1)*(Fintype.card T * passes (Fintype.card T) L + 2)
variable [Fintype α] (hr : ∀ t, (g.pilot tile t).Rational)
  {h : History α} {q b : ℕ} {D' : Decoder α β}

include hr in
theorem timed_continuation (r : ℕ) (v : ℝ → Goal α β)
    (hv : ∀ t ∈ g.lottery.support, ∀ l : History α, h ⊆ l →
      (g.pilot tile t).reads A P u ⊆ l → Timed l q b D' (v t)) :
    Timed h (q + overhead T L r) (b + signals T L r) D' (fun f z =>
      g.setup A P u tile r f (fun t => v t f z)) := by
  refine (Selection.timed g.lottery (g.cost A P u tile)
    (fun t => (g.pilot tile t).reads A P u) v ?_ ?_ hv r).mono le_rfl
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ g.lottery_bound) _)
  · exact fun t _ => (g.pilot tile t).cap_measured A P u (hr t) (List.Subset.refl _)
  · intro t _
    rw [Pilot.reads_length, g.length tile]

include hr in
theorem timed_setup (r : ℕ) :
    Timed h (overhead T L r) (signals T L r) (pair (discrete α ℝ) (scalar α))
      (fun f z => g.setup A P u tile r f (fun t => z (t,(g.pilot tile t).cap A P u f))) := by
  rw [← Nat.zero_add (overhead T L r), ← Nat.zero_add (signals T L r)]
  refine g.timed_continuation A P u tile hr r (fun t f z => z (t,(g.pilot tile t).cap A P u f)) ?_
  intro t _ l _ hl
  obtain ⟨a,ha,hval⟩ := (g.pilot tile t).cap_measured A P u (hr t) hl
  have hm := ha.map (fun c => (t,c))
  refine (Timed.result (q := 0) (D := pair (discrete α ℝ) (scalar α)) hm
    (fun _ he f => ⟨trivial, FiniteMenu.support_mono (hval f).1 (fun _ hq => he hq)⟩)).congr ?_
  exact fun f _ z => congrArg (fun c => z (t,c)) (hval f).2

variable [DecidableEq ι] [Fintype ι] (w : List ι)
    (π : ι → I) (x : I)
    (record : ∀ t, Table α → (g.pilot tile t).Outcome → ℕ)

include hr in
theorem timed_draw (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hu : u.Perm v) (hw : w.Perm u) {d : ℕ} (hl : u.length ≤ 2^d) (r : ℕ) :
    Timed h (8*d+4 + overhead T L r)
      (2*d + 2*passes (Fintype.card T) L + signals T L r) (reader α I) (fun f z =>
      g.setup A P w tile r f
        (fun t => ((g.pilot tile t).draw A P u v π x id (record t)).payoff f z)) := by
  refine g.timed_continuation A P w tile hr r
    (fun t => ((g.pilot tile t).draw A P u v π x id (record t)).payoff) ?_
  intro t _ l _ hl'
  rw [Pilot.reads_perm A P u w _ hw] at hl'
  rw [← g.length tile t]
  exact (g.pilot tile t).timed_paid A P u v π x (hr t) hl' ha hu hl (record t)

end Board
end
end SFM.PriceTransport

