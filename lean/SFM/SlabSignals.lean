module
public import SFM.SlabSlack
public import SFM.Resample

/-!
# Uniform slack from three finite signal laws

A world is first drawn from the retained posterior. Observations have an
arbitrary finite conditional law at that world. Only the transcript is
used to update the posterior, even when unrecorded seeds or continuous
price coefficients enter the observation. A fiber diameter accounts for
the difference between the true coefficients and the recorded information.

The internal tests use an ordinary price norm. The exterior test instead
uses a signed pair and the movement of the posterior in the augmented cost.
-/

@[expose] public section
namespace SFM.SlabSlack
open Finset Slab Posterior Competitor Transport
noncomputable section

variable {Ω I α ι σ β F J : Type*}

/-- The transcript is a finite-valued function on the joint support.
The auxiliary index can include all private random choices. -/
structure Signal (ν : Law Ω) (I : Type*) where
  n : ℕ
  prob : Ω → Fin n → ℝ
  nonneg : ∀ o ∈ ν.support, ∀ j, 0 ≤ prob o j
  total : ∀ o ∈ ν.support, ∑ j, prob o j = 1
  record : Ω → Fin n → ℕ
  reading : Ω → Fin n → I → ℝ

namespace Signal
variable {ν : Law Ω} (P : Signal ν I)

abbrev State := ↥ν.support × Fin P.n

def joint : Resample.Law P.State where
  p a := ν.prob a.1 * P.prob a.1 a.2
  nonneg a := mul_nonneg (ν.nonneg a.1 a.1.property) (P.nonneg a.1 a.1.property a.2)
  total := by
    rw [Fintype.sum_prod_type]
    have h (o : ν.support) : ∑ j, ν.prob o * P.prob o j = ν.prob o := by
      rw [← mul_sum, P.total _ o.property, mul_one]
    simp only [h, sum_coe_sort, ν.mass]

def observed (a : P.State) := P.record a.1 a.2
def sample (a : P.State) := P.reading a.1 a.2
def moment (o : Ω) (i : I) := ∑ j, P.prob o j * P.reading o j i

/-- Posterior mean of a hidden coordinate given the actual transcript. -/
def post (W : Ω → I → ℝ) (a : P.State) (i : I) :=
  Resample.posterior P.joint P.observed (fun b => W b.1 i) a

theorem post_centered (p : I → ℝ) (X : Ω → I → ℝ) (a : P.State)
    (ha : 0 < P.joint.p a) (i : I) :
    P.post (fun o j => p j - X o j) a i = p i - P.post X a i := by
  simp only [post, Resample.posterior, mul_sub, sum_sub_distrib, ← sum_mul,
    Resample.kernel_total P.joint P.observed ha, one_mul]

variable [Fintype I]

def Precise (η : ℝ) : Prop :=
  ∀ a b, 0 < P.joint.p a → 0 < P.joint.p b → P.observed a = P.observed b →
    ∑ i, |P.sample a i - P.sample b i| ≤ η

def Accurate (target : Ω → I → ℝ) (ε : ℝ) : Prop :=
  ∀ o ∈ ν.support, ∑ i, |target o i - P.moment o i| ≤ ε

theorem pair_moment (W : Ω → I → ℝ) :
    ν.mean (fun o => ∑ i, P.moment o i * W o i) =
      ∑ a, P.joint.p a * ∑ i, P.sample a i * W a.1 i := by
  rw [Fintype.sum_prod_type, Law.mean, ← sum_coe_sort]
  refine sum_congr rfl fun o _ => ?_
  simp only [joint, sample, moment, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

section
variable {target W : Ω → I → ℝ}

theorem bias_bound {ε r : ℝ} (hr : 0 ≤ r) (hb : P.Accurate target ε)
    (hx : ∀ o ∈ ν.support, ∀ i, |W o i| ≤ r) :
    |ν.mean (fun o => ∑ i, target o i * W o i) -
      ν.mean (fun o => ∑ i, P.moment o i * W o i)| ≤ ε * r := by
  rw [Law.mean, Law.mean, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ o ∈ ν.support, ν.prob o * (ε * r) := by
      refine sum_le_sum fun o ho => ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg (ν.nonneg o ho)]
      apply mul_le_mul_of_nonneg_left _ (ν.nonneg o ho)
      simp only [← sum_sub_distrib, ← sub_mul]
      refine (pairing_bound (fun i => target o i - P.moment o i) (W o) univ
        (fun i _ => hx o ho i)).trans ?_
      exact mul_le_mul_of_nonneg_right (hb o ho) hr
    _ = ε * r := by rw [← sum_mul, ν.mass, one_mul]

theorem movement_bound {C d : ℝ} {move : P.State → ℝ} (hC : 0 ≤ C)
    (hmove : ∀ a, 0 < P.joint.p a →
      |∑ i, P.sample a i * P.post W a i| ≤ C * move a)
    (hd : ∑ a, P.joint.p a * move a ≤ d) :
    |∑ a, P.joint.p a * ∑ i, P.sample a i * P.post W a i| ≤ C * d := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hd hC)
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [abs_mul, abs_of_nonneg (P.joint.nonneg a), mul_left_comm C]
  rcases (P.joint.nonneg a).eq_or_lt with ha | ha
  · rw [← ha, zero_mul, zero_mul]
  exact mul_le_mul_of_nonneg_left (hmove a ha) ha.le

/-- The three error terms are the bias of the sampler, the diameter within
recorded fibers, and the resulting movement of the posterior. -/
theorem correlation_bound {ε r η C d : ℝ} {move : P.State → ℝ}
    (hr : 0 ≤ r) (hC : 0 ≤ C) (hb : P.Accurate target ε) (hp : P.Precise η)
    (hx : ∀ o ∈ ν.support, ∀ i, |W o i| ≤ r)
    (hmove : ∀ a, 0 < P.joint.p a →
      |∑ i, P.sample a i * P.post W a i| ≤ C * move a)
    (hd : ∑ a, P.joint.p a * move a ≤ d) :
    |ν.mean (fun o => ∑ i, target o i * W o i)| ≤ ε * r + η * r + C * d := by
  have h₁ := P.bias_bound hr hb hx
  rw [P.pair_moment W] at h₁
  have h₂ := Resample.resampling_bound P.joint P.observed P.sample (fun a => W a.1)
    hr hp (fun a _ => hx a.1 a.1.property)
  have h₃ := P.movement_bound hC hmove hd
  refine le_trans ?_ (add_le_add (add_le_add h₁ h₂) h₃)
  exact sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans (abs_sub_le _ _ _))

end

/-- Data for an exact bounded reading, such as a sampled reference slab
or a signed exchange restricted to the treated labels. -/
structure Internal (target W : Ω → I → ℝ) (budget : ℝ) where
  η : ℝ
  C : ℝ
  d : ℝ
  move : P.State → ℝ
  nonneg : 0 ≤ C
  exactMean : ∀ o ∈ ν.support, P.moment o = target o
  precise : P.Precise η
  cap : ∀ a, 0 < P.joint.p a → Slab.norm (P.sample a) univ ≤ C
  positive : ∀ a, 0 < P.joint.p a → 0 ≤ move a
  movement : ∀ a, 0 < P.joint.p a → ∀ i, |P.post W a i| ≤ move a
  average : ∑ a, P.joint.p a * move a ≤ d
  small : 2 * η + C * d ≤ budget

theorem internal_test {target W : Ω → I → ℝ} {budget : ℝ}
    (hx : ∀ o ∈ ν.support, ∀ i, |W o i| ≤ 2)
    (h : P.Internal target W budget) :
    |ν.mean (fun o => ∑ i, target o i * W o i)| ≤ budget := by
  have hb : P.Accurate target 0 := by
    intro o ho
    simp [h.exactMean o ho]
  have hmove (a) (ha : 0 < P.joint.p a) :
      |∑ i, P.sample a i * P.post W a i| ≤ h.C * h.move a :=
    (pairing_bound _ _ univ (fun i _ => h.movement a ha i)).trans
      (mul_le_mul_of_nonneg_right (h.cap a ha) (h.positive a ha))
  refine (P.correlation_bound (by norm_num) h.nonneg hb h.precise hx hmove h.average).trans ?_
  linarith only [h.small]

variable [DecidableEq I]

/-- A possibly biased sample on the augmented representatives. The cap is
on its absolute coefficient times the distance of the selected pair. -/
structure Exterior (cost : I → I → ℝ) (target W : Ω → I → ℝ) (budget : ℝ) where
  ε : ℝ
  η : ℝ
  C : ℝ
  d : ℝ
  move : P.State → ℝ
  nonneg : 0 ≤ C
  bias : P.Accurate target ε
  precise : P.Precise η
  pair : ∀ a, 0 < P.joint.p a → ∃ x y c,
    P.sample a = signedPair x y c ∧ |c| * cost x y ≤ C
  positive : ∀ a, 0 < P.joint.p a → 0 ≤ move a
  movement : ∀ a, 0 < P.joint.p a → ∀ i j,
    |P.post W a i - P.post W a j| ≤ move a * cost i j
  average : ∑ a, P.joint.p a * move a ≤ d
  small : ε + η + C * d ≤ budget

theorem exterior_test {target W : Ω → I → ℝ} {budget : ℝ} {cost : I → I → ℝ}
    (hx : ∀ o ∈ ν.support, ∀ i, |W o i| ≤ 1)
    (h : P.Exterior cost target W budget) :
    |ν.mean (fun o => ∑ i, target o i * W o i)| ≤ budget := by
  have hmove (a) (ha : 0 < P.joint.p a) :
      |∑ i, P.sample a i * P.post W a i| ≤ h.C * h.move a := by
    obtain ⟨x, y, c, heq, hcap⟩ := h.pair a ha
    simp only [heq, signedPair, sub_mul, ite_mul, zero_mul, sum_sub_distrib,
      sum_ite_eq', mem_univ, ↓reduceIte, ← mul_sub, abs_mul]
    refine (mul_le_mul_of_nonneg_left (h.movement a ha x y) (abs_nonneg c)).trans ?_
    rw [mul_comm (h.move a), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcap (h.positive a ha)
  refine (P.correlation_bound zero_le_one h.nonneg h.bias h.precise hx hmove h.average).trans ?_
  simpa only [mul_one] using h.small

end Signal

variable [Fintype α] [Fintype ι] [Fintype σ] [DecidableEq α] [DecidableEq ι]
  [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β} {s : Scale ι}

namespace Family
variable (H : Family D r s Ω J)

def insideW (o : Ω) := D.contrast ((H.V o).centered H.p)
def outsideW (o : Ω) := augment (fun i => (H.V o).centered H.p (D.leader i))

def repPrice (o : Ω) := balanced (totals D.A (H.μ.vector (H.b o)))

def keptPrice (o : Ω) (x : α) :=
  ∑ z : σ, if 2 * (H.V o).allowance z < Slab.norm (H.V o).b (D.region z) then 0
    else if x ∈ D.region z then (H.V o).b x else 0

def changePrice (o : Ω) (x : α) :=
  if x ∈ D.treated then H.μ.vector (H.b o) x - (H.V o).b x else 0

def normalized (P : Ω → I → ℝ) (o : Ω) (i : I) := P o i / H.θ o

theorem normalized_eq [Fintype I] (P W : Ω → I → ℝ) (Y : Ω → ℝ)
    (h : ∀ o, ∑ i, P o i * W o i = Y o) :
    H.ν.mean (fun o => ∑ i, H.normalized P o i * W o i) = H.ν.nav H.θ Y := by
  unfold Law.mean Law.nav scaledMean
  refine sum_congr rfl fun o _ => ?_
  rw [← h o]
  simp only [normalized, div_mul_eq_mul_div]
  simp only [div_eq_mul_inv, sum_mul]

theorem repPrice_eq (o : Ω) :
    ∑ i, H.repPrice o i * H.outsideW o i = H.outer o := by
  rw [Fintype.sum_option]
  simp only [repPrice, balanced, outsideW, augment, mul_zero, zero_add, Visit.centered,
    outer, exterior]

theorem keptPrice_eq (o : Ω) :
    ∑ x, H.keptPrice o x * H.insideW o x = H.kept o := by
  simp only [keptPrice, sum_mul, kept, Visit.keptPair]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : 2 * (H.V o).allowance z < Slab.norm (H.V o).b (D.region z)
  · simp [hz]
  simp only [hz, ↓reduceIte, ite_mul, zero_mul, sum_ite_mem, univ_inter, insideW, Layout.pairing]

theorem changePrice_eq (o : Ω) :
    ∑ x, H.changePrice o x * H.insideW o x = H.change o := by
  unfold change internal
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ D.treated
  · simp only [changePrice, hx, ↓reduceIte, insideW, Pi.sub_apply]
  simp only [insideW, Layout.contrast, D.outside_rep hx, sub_self, mul_zero]

theorem centered_le (o : Ω) (x : α) : |(H.V o).centered H.p x| ≤ 1 := by
  have h₁ : 0 ≤ H.p x := sum_nonneg fun a ha =>
    mul_nonneg (H.ν.nonneg a ha) (bit_nonneg _ _)
  have h₂ : H.p x ≤ 1 := by
    refine le_trans ?_ H.ν.mass.le
    exact sum_le_sum fun a ha => mul_le_of_le_one_right (H.ν.nonneg a ha) (bit_le_one _ _)
  unfold Visit.centered
  exact abs_le.mpr ⟨by linarith only [h₁, bit_le_one (H.V o).X x],
    by linarith only [h₂, bit_nonneg (H.V o).X x]⟩

theorem insideW_le (o : Ω) (x : α) : |H.insideW o x| ≤ 2 := by
  unfold insideW Layout.contrast
  exact (abs_sub _ _).trans (by linarith only [H.centered_le o x, H.centered_le o (D.rep x)])

theorem outsideW_le (o : Ω) (i : Option ι) : |H.outsideW o i| ≤ 1 := by
  cases i with
  | none => simp [outsideW, augment]
  | some i => exact H.centered_le o (D.leader i)

/-- The posterior movement of each hidden label, for either type of reading. -/
def movement (P : Signal H.ν I) (a : P.State) (x : α) :=
  H.p x - Resample.posterior P.joint P.observed (fun b => bit (H.V b.1).X x) a

theorem post_internal (P : Signal H.ν α) (a : P.State) (ha : 0 < P.joint.p a) (x : α) :
    P.post H.insideW a x = D.contrast (H.movement P a) x := by
  simp only [insideW, Signal.post, Layout.contrast, Visit.centered, movement,
    Resample.posterior, mul_sub, sum_sub_distrib, ← sum_mul,
    Resample.kernel_total P.joint P.observed ha, one_mul]

theorem post_exterior (P : Signal H.ν (Option ι)) (a : P.State) (ha : 0 < P.joint.p a)
    (i : Option ι) :
    P.post H.outsideW a i = augment (fun j => H.movement P a (D.leader j)) i := by
  cases i <;> simp only [outsideW, Signal.post, augment, Visit.centered, movement,
    Resample.posterior, mul_zero, sum_const_zero, mul_sub, sum_sub_distrib, ← sum_mul,
    Resample.kernel_total P.joint P.observed ha, one_mul]

/-- Separate choices of experiments, all starting at the same retained
posterior. Their hidden variables are fixed by the layout and the minimizers. -/
structure Signals (k : ℝ) where
  ext : Signal H.ν (Option ι)
  ref : Signal H.ν α
  exc : Signal H.ν α
  exterior : ext.Exterior s.cost (H.normalized H.repPrice) H.outsideW (1 / k ^ 3)
  reference : ref.Internal (H.normalized H.keptPrice) H.insideW ((1 / k ^ 3) / 2)
  exchange : exc.Internal (H.normalized H.changePrice) H.insideW ((1 / k ^ 3) / 2)

theorem tests_of_signals {k : ℝ} (Z : H.Signals k) : H.Tests k := by
  constructor
  · rw [← H.normalized_eq _ _ _ H.repPrice_eq]
    exact Z.ext.exterior_test (fun o _ => H.outsideW_le o) Z.exterior
  · rw [← H.normalized_eq _ _ _ H.keptPrice_eq]
    exact Z.ref.internal_test (fun o _ => H.insideW_le o) Z.reference
  · rw [← H.normalized_eq _ _ _ H.changePrice_eq]
    exact Z.exc.internal_test (fun o _ => H.insideW_le o) Z.exchange

variable [Fintype F] [Nonempty F] [DecidableEq F] (G : Geometry D s H.p F)

/-- The four-charge comparison directly from finite reading laws, transcript
precision, movement and exposure bounds, and the geometric margins. -/
theorem uniform_of_signals {k τ L : ℝ} (he : H.Exposure G L) (hm : H.Margins G k τ)
    (hedge : H.EdgeControl k τ) (Z : H.Signals k) :
    H.ν.nav H.θ H.delta + (1 / 4) * H.ν.nav H.θ (fun o => s.g₀ * H.endpoint o) +
      s.κ / 4 * H.ν.nav H.θ (H.transport G) +
      1 / (2 * k ^ 4) * H.ν.nav H.θ H.gap ≤
      G.tariff (tilt k) L * H.ν.nav H.θ H.budget + 1 / k ^ 2 :=
  H.uniform_slack G he hm hedge (H.tests_of_signals Z)

end Family

end
end SFM.SlabSlack
