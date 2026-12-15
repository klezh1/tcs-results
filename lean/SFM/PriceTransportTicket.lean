module

public import SFM.PriceTransportTimedSetup
public import SFM.PriceTransportTimedMarks

/-!
# Returning a discrete record with a paid continuation

A ticket certifies an arbitrary property of one public installation
record on every extension of the paid history. The certificate is
checked at every program leaf, including paths of probability zero.
-/

@[expose] public section
namespace SFM.PriceTransport
open Finset MeasuredSample
open scoped Classical
noncomputable section

variable {α Y Z : Type}

def Ticket (E : History α → Y → Prop) : Decoder α Y :=
  ⟨Y, fun _ y => y, fun h y => ∀ l : History α, h ⊆ l → E l y⟩

namespace Ticket
variable {E : History α → Y → Prop} {F : History α → Z → Prop}
    {h l : History α} {y : Y}

theorem get (hy : (Ticket E).paid h y) : E h y :=
  hy h (List.Subset.refl _)

theorem extend (hy : (Ticket E).paid h y) (hl : h ⊆ l) : (Ticket E).paid l y :=
  fun u hu => hy u (fun {_} hx => hu (hl hx))

variable [Fintype α] [DecidableEq α] {q b d e : ℕ} {v : Goal α Y} {D : Decoder α Z}

theorem fixed (hy : (Ticket E).paid h y) :
    Timed h q b (Ticket E) (fun _ g => g y) :=
  Timed.result (D := Ticket E) (Public.const h y) (fun _ hl _ => extend hy hl)

theorem post (hv : Timed h q b (Ticket E) v) {k : Y → Goal α Z}
    (hk : ∀ l, h ⊆ l → ∀ y, (Ticket E).paid l y → Timed l d e D (k y)) :
    Timed h (q+d) (b+e) D (fun f g => v f (fun y => k y f g)) :=
  hv.post (k := k) hk

theorem use (hv : Timed h q b (Ticket E) v) {k : Y → Goal α Z}
    (hk : ∀ l, h ⊆ l → ∀ y, E l y → Timed l d e D (k y)) :
    Timed h (q+d) (b+e) D (fun f g => v f (fun y => k y f g)) :=
  post hv (k := k) fun l hl y hy => hk l hl y (get hy)

theorem map (hv : Timed h q b (Ticket E) v) (a : Y → Z)
    (ha : ∀ l, h ⊆ l → ∀ y, E l y → F l (a y)) :
    Timed h q b (Ticket F) (fun f g => v f (fun y => g (a y))) :=
  post hv (d := 0) (e := 0) (k := fun y _ g => g (a y))
    (fun _ hl y hy => fixed (fun u hu => ha u (fun {_} hx => hu (hl hx)) y (hy u hu)))

theorem forget (hv : Timed h q b (Ticket E) v) :
    Timed h q b (discrete α Y) v :=
  post hv (d := 0) (e := 0) (k := fun y _ g => g y)
    (fun _ _ y _ => Timed.fixed _ _ _ y)

theorem buy (a : Y) (s : History α)
    (ha : ∀ l, h ⊆ l → s ⊆ l → E l a) :
    Timed h s.length 0 (Ticket E) (fun _ g => g a) := by
  rw [← Nat.zero_add s.length]
  exact timed_read s (fixed (fun l hl =>
    ha l (fun {_} hx => hl (List.mem_append.mpr (Or.inr hx)))
      (fun {_} hx => hl (List.mem_append.mpr (Or.inl hx)))))

end Ticket

namespace Board
variable {T ι : Type} [Fintype T] [Fintype α] [DecidableEq α]
    (A : ι → Finset α) (P : Finset α) (u : List ι) {D : T → T → ℝ} {L : ℕ}
    (g : Fields T D L) (tile : ι → T) {h : History α}

def installed (l : History α) (t : ℝ) :=
  t ∈ g.lottery.support ∧ (g.pilot tile t).reads A P u ⊆ l

theorem timed_record (hr : ∀ t, (g.pilot tile t).Rational) (r : ℕ) :
    Timed h (overhead T L r) (signals T L r)
      (Ticket (g.installed A P u tile)) (g.setup A P u tile r) := by
  rw [← Nat.zero_add (overhead T L r), ← Nat.zero_add (signals T L r)]
  exact g.timed_continuation A P u tile hr r (fun t _ z => z t)
    (fun _ ht _ _ hl => Ticket.fixed (fun _ hk => ⟨ht,fun {_} hx => hk (hl hx)⟩))

end Board
end
end SFM.PriceTransport
