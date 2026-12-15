module
public import SFM.EpochCountsStops
public import SFM.CenterUpdateDensity

/-!
# Computing the offered pairs from an observation history

A schedule supplies the public check times, disjoint epoch intervals
and unfixed representatives known at birth. It need not predict its
terminal time. At each check we evaluate the original support test on
the ordinary posterior, regardless of the hidden acceptance flag.
-/

@[expose] public section
namespace SFM.EpochCounts
open Finset Movement Resample Information Ticks Ticks.History Budget CenterUpdate
open scoped Classical
noncomputable section

variable {Ω T L E : Type*} [Fintype Ω] {H : History Ω T} {N : ℕ}

structure Schedule (H : History Ω T) (L E : Type*) (N : ℕ) where
  born : E → Stop H
  finish : E → Stop H
  intervals : InformationCost.Intervals N born finish
  active : E → Ω → Finset L
  public_labels : ∀ e a b, (born e).view a = (born e).view b → active e a = active e b
  check : ℕ → Ω → Prop
  public_check : ∀ t a b, H.info t a = H.info t b → (check t a ↔ check t b)

/-- Even rows of mass zero get a formal readout so public equality is
unconditional. On a positive row these are the actual birth coefficients. -/
def coefficient (s : Scale) (X : L → Ω → Bool) (w : Ω → ℝ) (U : Finset L) (i : L) :=
  Density.coeff s {x | ∃ W : Finset L, W ⊆ U ∧ s.p 31680000 ≤ W.card ∧
      ∀ k ∈ W, |x - means X w k| ≤ s.p (-960000)/20} (means X w i)

def ordinary (X : L → Ω → Bool) (w : Ω → ℝ) (hn : ∀ x, 0 ≤ w x) (ht : ∑ x, w x = 1) :
    Visit L Ω where
  law := ⟨w,hn,ht⟩
  X := X
  G _ := True
  mass := by simp [prob,flag,ht]; norm_num

namespace Schedule
variable (U : Schedule H L E N) (s : Scale) (X : L → Ω → Bool)

def source (e : E) (a : Ω) := kernel H.μ (U.born e).view a

def first (e : E) {a : Ω} (ha : 0 < H.μ.p a) :=
  ordinary X (U.source e a) (kernel_nonneg _ _ _) (kernel_total _ _ ha)

def now (H : History Ω T) (t : ℕ) {a : Ω} (ha : 0 < H.μ.p a) :=
  ordinary X (kernel H.μ (H.info t) a) (kernel_nonneg _ _ _) (kernel_total _ _ ha)

def available (t : ℕ) (a : Ω) (e : E) :=
  (U.born e).time a < t ∧ t ≤ (U.finish e).time a ∧ U.check t a

theorem current_birth {t : ℕ} {a b : Ω} (he : H.info t a = H.info t b)
    {e : E} (h : U.available t a e) :
    U.available t b e ∧ (U.born e).view a = (U.born e).view b := by
  have hb := (U.born e).known _ _ _ he h.1.le
  refine ⟨⟨hb ▸ h.1,?_,(U.public_check _ _ _ he).mp h.2.2⟩,?_⟩
  · by_contra! ht
    exact h.2.1.not_gt (((U.finish e).known _ _ _ he.symm ht.le) ▸ ht)
  · rw [Stop.view,Stop.view,H.earlier h.1.le he,hb]

def fails (r : ℝ) (t : ℕ) (a : Ω) (e : E) (z : L × L) :=
  let w := U.source e a
  let x := means X w
  let y := means X (kernel H.μ (H.info t) a)
  let d := gap (fun _ => True) (X z.1) (X z.2) w
  let q := coefficient s X w (U.active e a)
  s.p (-32000032) ≤ d ∧ s.p (-4) *
    (birthMetric s (q z.1) (q z.2) d (x z.1 - x z.2) + r * d) <
    |(y z.1 - y z.2) - (x z.1 - x z.2)|

def edgeAt (t : ℕ) (a : Ω) (e : E) (z : L × L) : MatchedPair L :=
  ⟨z.1,z.2,(U.born e).time a,t⟩

def batchAt (r : ℝ) (t : ℕ) (a : Ω) (e : E) :=
  (((U.active e a) ×ˢ (U.active e a)).filter (U.fails s X r t a e)).image (U.edgeAt t a e)

theorem batch_known (r : ℝ) {t : ℕ} {a b : Ω} (he : H.info t a = H.info t b)
    (e : E) (h : U.available t a e) :
    U.batchAt s X r t a e = U.batchAt s X r t b e := by
  have hv := (U.current_birth he h).2
  have hb : (U.born e).time a = (U.born e).time b := congrArg Prod.fst hv
  have hw : U.source e a = U.source e b := fiber_eq _ _ hv
  have hk : U.fails s X r t a e = U.fails s X r t b e := by
    funext z
    unfold fails
    rw [hw,U.public_labels e a b hv,fiber_eq H.μ _ he]
  have hz : U.edgeAt t a e = U.edgeAt t b e := by
    funext z
    rw [edgeAt,edgeAt,hb]
  rw [batchAt,batchAt,hz,hk,U.public_labels e a b hv]

variable [Fintype E]

def offers (r : ℝ) : Selection.Offers H L where
  batch t a := (univ.filter (U.available t a)).biUnion (U.batchAt s X r t a)
  time t a p hp := by
    obtain ⟨e,_,he⟩ := mem_biUnion.mp hp
    obtain ⟨z,_,rfl⟩ := mem_image.mp he
    rfl
  known t a b he := by
    have hh : U.available t a = U.available t b := funext fun e => propext
      ⟨fun h => (U.current_birth he h).1,fun h => (U.current_birth he.symm h).1⟩
    apply biUnion_congr (congrArg (fun P => univ.filter P) hh)
    exact fun e hm => U.batch_known s X r he e (mem_filter.mp hm).2

theorem in_batch {r : ℝ} {t : ℕ} {a : Ω} {p : MatchedPair L} :
    p ∈ (U.offers s X r).batch t a ↔
      ∃ e, U.available t a e ∧ ∃ z : L × L, z.1 ∈ U.active e a ∧ z.2 ∈ U.active e a ∧
        U.fails s X r t a e z ∧ U.edgeAt t a e z = p := by
  constructor
  · intro hp
    obtain ⟨e,he,hq⟩ := mem_biUnion.mp hp
    obtain ⟨z,hz,hp⟩ := mem_image.mp hq
    obtain ⟨hz,hf⟩ := mem_filter.mp hz
    exact ⟨e,(mem_filter.mp he).2,z,(mem_product.mp hz).1,(mem_product.mp hz).2,hf,hp⟩
  · rintro ⟨e,he,z,hi,hj,hf,hp⟩
    exact mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩,
      mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,hf⟩,hp⟩⟩

theorem selected {r : ℝ} {a : Ω} {p : MatchedPair L}
    (h : p ∈ (U.offers s X r).final N a) :
    ∃ e, U.available p.chosen a e ∧ p.birth = (U.born e).time a ∧
      p.left ∈ U.active e a ∧ p.right ∈ U.active e a ∧
      U.fails s X r p.chosen a e (p.left,p.right) := by
  obtain ⟨e,he,z,hi,hj,hf,hp⟩ :=
    (U.in_batch s X).mp ((U.offers s X r).offered h).2.1
  have hl : z.1 = p.left := congrArg MatchedPair.left hp
  have hr : z.2 = p.right := congrArg MatchedPair.right hp
  exact ⟨e,he,(congrArg MatchedPair.birth hp).symm,hl ▸ hi,hr ▸ hj,
    by rw [← hl,← hr]; exact hf⟩

end Schedule
end
end SFM.EpochCounts
