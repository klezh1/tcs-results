module

public import SFM.CenterUpdateEdges
public import SFM.EpochCountsHost
public import SFM.SlabLocalBirthScale

/-!
# From the current public ledger to a live center

The computation takes two rows, one for the last reset and one for
the present time. Birth coefficients, intervals and the mesh are
constructed here. The inputs to the row tests concern the actual
ordinary and retained probabilities and the selected supports.
-/

@[expose] public section
namespace SFM.CenterUpdate.Host
open Finset Budget EpochCounts Movement Resample Information Ticks Ticks.History
open scoped Classical
noncomputable section

variable {V L Ω : Type*} [Fintype V] [Fintype L] [Fintype Ω] {s : Scale} {n : ℕ}

def priority (lo hi : V) (i : V) : ℕ :=
  if i = lo ∨ i = hi then 0 else (Fintype.equivFin V i).val + 1

theorem fixed_priority (lo hi : V) {i : V} (h₁ : i ≠ lo) (h₂ : i ≠ hi) :
    priority lo hi lo < priority lo hi i ∧ priority lo hi hi < priority lo hi i := by
  simp [priority,h₁,h₂]

theorem rep_free {v : Visit V Ω} {lo hi : V} (hv : v.Ends lo hi)
    {Z : Finset V} (hf : ∀ i ∉ Z, i ≠ lo → i ≠ hi → ∀ j, v.raw i j = 0 → j = i) :
    ∀ i ∉ Z, v.rep (priority lo hi) i = i := by
  have hp := v.rep_pinned _ hv (fun _ h₁ h₂ => fixed_priority _ _ h₁ h₂)
  intro i hi'
  by_cases h₁ : i = lo
  · exact h₁.symm ▸ hp.1
  by_cases h₂ : i = hi
  · exact h₂.symm ▸ hp.2
  exact v.rep_unique _ (hf i hi' h₁ h₂)

/-- Public information fixed for an ordinary epoch. The two world bits
are constant pointwise, as in the projection of an original label set. -/
structure Epoch (s : Scale) (n : ℕ) (V L Ω : Type*) [Fintype V] [Fintype L] [Fintype Ω] where
  B : Names V L
  X : L → Ω → Bool
  μ : Law Ω
  D : Grid s n
  birth : ℕ
  low : ∀ o, X (B.label B.lo) o = false
  high : ∀ o, X (B.label B.hi) o = true
  hn : 2 ≤ n
  scale : s.n = (n : ℝ)
  card : Fintype.card V ≤ n + 2
  poly : (matchingFactor n : ℝ)^4 ≤ s.p 1
  separated : B.separated X μ s

namespace Epoch
variable (E : Epoch s n V L Ω)

def first := E.B.first E.X E.μ

def coefficients := E.B.coeff E.X E.μ s

def line := SlabLocal.Birth.scaled s E.first.p E.first.p_range

abbrev SlabIndex := ↥E.line.slots

abbrev SlotIndex := Slot E.D V

def order := priority E.B.lo E.B.hi

/-- The dyadic mesh depends only on the scale. -/
def mesh (s : Scale) := (Repair.Dyadic.choose s).choose

def round (s : Scale) : Rounding (s.p (-32000383)) where
  toReal := Repair.Dyadic.point (mesh s)
  range := (Repair.Dyadic.rounding (mesh s)).range
  close y h _ := (Repair.Dyadic.point_close _ y h).trans (Repair.Dyadic.choose s).choose_spec.range.2
  mono := Repair.Dyadic.point_mono _

theorem positions :
    ((univ.image (E.line.intervals.angle ∅ (s.p (-31360000)) E.first.p (round s).toReal)).card : ℝ)
    ≤ 862 * s.p 31999680 := by
  refine SlabLocal.Birth.occupancy s E.first.p E.first.p_range
    (Repair.Dyadic.choose s).choose_spec ?_ _
  rw [E.scale]
  exact_mod_cast E.card

theorem labels (z : E.SlabIndex) : ((E.line.intervals.labels z).card : ℝ) ≤ s.p 32000 :=
  SlabLocal.Birth.slab_size s E.first.p E.first.p_range z

theorem endpoints : E.first.Ends E.B.lo E.B.hi := ⟨E.low,E.high⟩

/-- The passed tests at one row. The support is the extension of the
ledger by the current ordinary law. -/
structure Row where
  ν : Law Ω
  G : Ω → Prop
  t : ℕ
  P : Ledger L E.D.Radius
  valid : P.Valid t
  live : (E.B.now E.X E.μ ν E.D P E.birth t).Live t
  mass : 1 - prob ν.p G ≤ s.p (-31360000)
  half : 1/2 ≤ prob ν.p G
  fresh : E.first.Fresh (E.B.visit E.X ν G half) (s.p (-4))
  floor : (E.B.visit E.X ν G half).Floor s

namespace Row
variable {E} (R : E.Row)

def visit := E.B.visit E.X R.ν R.G R.half

def stack := E.B.now E.X E.μ R.ν E.D R.P E.birth R.t

def supports := E.B.list E.X E.μ R.ν E.D R.P E.birth R.t

theorem ends : R.visit.Ends E.B.lo E.B.hi := ⟨E.low,E.high⟩

def ready : Ready E.coefficients R.visit R.supports (s.p (-3)/16) :=
  E.B.ready E.X E.μ R.ν E.D R.P E.birth R.t R.half R.valid E.separated
    E.low E.high E.hn E.scale E.card E.poly R.live R.fresh R.mass

include R in
theorem slack : 32 * s.p (-4) ≤ s.p (-3)/16 :=
  (R.stack.slack R.t E.hn E.card E.poly R.live).2.1

theorem high {Z : Finset V}
    (hz : ∀ k, s.p (-960000) < E.D.radius k → R.stack.support k R.t ⊆ Z) :
    ∀ k, s.p (-960000) < R.supports.r k → ∀ i ∉ R.supports.exterior k, i ∈ Z := by
  intro k hk i hi
  have hh : i ∈ R.stack.piece (decks E.D E.first) R.t k.1 k.2 := not_not.mp
    (fun hn => hi (mem_compl.mpr hn))
  exact hz _ hk (R.stack.inside _ _ _ _ hh)

theorem agrees (T : E.Row)
    (hh : ∀ k, s.p (-960000) < E.D.radius k →
      R.stack.support k R.t = T.stack.support k T.t) :
    ∀ k, s.p (-960000) < R.supports.r k → R.supports.exterior k = T.supports.exterior k := by
  rintro ⟨k, _ | ⟨g,f,j⟩⟩ hk
  · change s.p (-960000) < E.D.radius k at hk
    change (R.stack.piece (decks E.D E.first) R.t k none)ᶜ =
      (T.stack.piece (decks E.D E.first) T.t k none)ᶜ
    rw [Stack.piece,Stack.piece,hh k hk]
  · change s.p (-960000) < E.D.radius k at hk
    change (R.stack.piece (decks E.D E.first) R.t k (some (g,f,j)))ᶜ =
      (T.stack.piece (decks E.D E.first) T.t k (some (g,f,j)))ᶜ
    rw [Stack.piece,Stack.piece,ite_eq_right hk.not_ge,ite_eq_right hk.not_ge]

end Row

/-- The checks between a reset and a later visit. Only the large
supports have to agree. -/
structure Watch (R T : E.Row) (Z : Finset V) : Prop where
  low : E.B.lo ∉ Z
  high : E.B.hi ∉ Z
  support : ∀ k, s.p (-960000) < E.D.radius k → T.stack.support k T.t ⊆ Z
  same : ∀ k, s.p (-960000) < E.D.radius k → R.stack.support k R.t = T.stack.support k T.t
  first : E.first.Off R.visit Z (s.p (-960000))
  now : E.first.Off T.visit Z (s.p (-960000))
  stored : R.visit.Stored T.visit (s.p (-960000))

variable {E} {R T : E.Row} {Z : Finset V}

theorem Row.same_radius (R T : E.Row) : R.supports.r = T.supports.r := by
  funext k
  change E.D.radius k.1 = E.D.radius k.1
  rfl

def Watch.current (h : E.Watch R T Z) : Current s V Ω E.SlabIndex E.SlotIndex :=
  Current.setup (S := R.supports) (T := T.supports) E.endpoints R.ends T.ends E.coefficients E.order Z h.low h.high
    (T.high h.support) R.ready T.ready h.first h.now R.floor T.floor h.stored
    (R.same_radius T) (R.agrees T h.same) E.line.intervals E.labels (round s) R.slack

theorem Watch.sites (h : E.Watch R T Z) (hz : (Z.card : ℝ) ≤ s.p 2240000) :
    ((univ.image h.current.q).card : ℝ) ≤ 863 * s.p 31999680 := by
  have hp : Positions E.first.p Z (s.p (-31360000)) h.current.c := h.current.trial
  have hh := Nat.cast_le (α := ℝ) |>.mpr
    (E.line.intervals.count_angles (s.nn _) hp E.first.p_range (round s).toReal)
  rw [Nat.cast_add] at hh
  have he := E.line.intervals.exposure_scaled s (s.mono (by decide)) (s.mono (by decide)) E.labels hz
  change ((univ.image h.current.q).card : ℝ) ≤ _ + _ at hh
  refine hh.trans ((add_le_add E.positions he).trans ?_)
  linarith only [s.mono (show (2944000 : ℤ) ≤ 31999680 by decide)]

end Epoch
end
end SFM.CenterUpdate.Host
