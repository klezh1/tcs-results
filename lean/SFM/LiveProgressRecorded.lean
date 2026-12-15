module

public import SFM.LiveProgressChoice
public import SFM.LiveProgressWeights
public import SFM.LiveProgressCatalog

/-!
# Pressure of a physical sparse entry

Both distance comparisons, the contracted support and the two sets
of fields are fixed by one design. The observations still needed are
the slot signatures, the comparison grid and the physical launch.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate Sparse.Parity PressureAssembly
open scoped Classical
noncomputable section

variable {V Ω σ κ α β : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  [LinearOrder β] {r : α ↪ β} (A : Frame P.layout r (scale P k) Ω)
  (Y : R.Plans P) (Q : Strips.Decisions A Y)
  (j : Entries V κ n) (i : R.Groups j)

theorem range (hm : ∀ o ∈ A.ν.support, A.B o = R.total P A Y Q o)
    (o : Ω) (ho : o ∈ A.ν.support) :
    0 ≤ (R.windows P A Y Q j i).weighted o ∧
      (R.windows P A Y Q j i).weighted o ≤ s.n ^ 10 * A.θ o :=
  (R.profile P A Y Q hm).range j i (Frame.period_lower R.tick.lower _ _) o ho

def gap (V : Type) [Fintype V] (n : ℕ) := Sparse.loss 2 (fraction V n)

def divisions (V : Type) [Fintype V] (n d : ℕ) :=
  Sparse.divisions (Fintype.card V) (slope V d) (2 * Boost.distortion (Fintype.card V))
    2 (fraction V n)

def fresh (j : Entries V κ n) :=
  Sparse.freshFields (lift P) (H.G.factor j.1) (slope V d) (fraction V n)
    (Repair.Dyadic.unit d) (R.sheets.depth j.1) (R.sheets.data j.1)

variable {γ δ : Type} [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
  {L : Side α P.Index (Rows (n^2)) γ} {M : Side α P.Index (Rows (n^2)) δ}
  {I E Z : Type} [Fintype I] [Fintype Z] {J : I → Type} {T : Tests E}
  {h : A.Positive} {S : ∀ u, A.Setting (J u)}
  {g b : ℝ} {N : ℕ}

def Slots (b : ℝ) (L : Side α P.Index (Rows (n^2)) γ) : Prop :=
  ∀ u m, ∀ x ∈ L.tilesOf u m, ∀ y ∈ L.tilesOf u m,
    Sparse.Match (R.height j i / b) P.layout.q (R.fresh P j) x y ∧
      (R.height j i ≤ s.n ^ ((-1:ℝ)/3) →
        Sparse.Match (R.height j i / b) P.layout.q (R.both P) x y)

theorem trial (O : P.OnRows A) (hl : gap V n ≤ s.p 1)
    (hb : divisions V n d ≤ b) (hB : b ≤ s.p 1)
    (hs : H.G.factor j.1 ^ 2 * ((H.G.outside j.1)ᶜ.card : ℝ) ≤ s.p (-16))
    (sides : Plan.Sides A (Q j) i L M g)
    (slots : R.Slots P j i b L)
    (record : (R.windows P A Y Q j i).Recording h S L M Z N g)
    (launch : record.Launch s T) (hn : s.n ≤ N) :
    (R.windows P A Y Q j i).SparseTrial s T h S (R.height j i)
      (Sparse.weight N (gap V n) g) :=
  (R.sheets.valid j.1).recorded (P := Y j) (Q := Q j) (i := i) (k := j.2)
    ((install P).live j.1) (fun _ => H.coeff.hi _)
    (Sparse.boost_cap (key := k) (install P) (s.mono (show (-14912000 : ℤ) ≤ -14911999 by decide)))
    (show 1 ≤ 2 * Boost.distortion (Fintype.card V) by
      linarith only [Boost.distortion_ge (Fintype.card V)])
    (R.net.separates (install P) R.room.auxiliary (mesh_bound R.tick) (R.separates P))
    one_le_two hl hb hB (chart P O j.1) (atoms P O j.1) hs sides slots record launch hn

end
end SFM.LiveProgress.Reset.Design
