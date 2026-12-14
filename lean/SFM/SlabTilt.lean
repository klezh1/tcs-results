module
public import SFM.SlabPairing
public import SFM.CompetitorReserve
public import SFM.RadixLoss

/-!
# Combining the reserve with the gap identity

The separating fields supply both support estimates via the radix ordering
theorem. The shift at a representative is fixed by the center and the
posterior. We split the resulting pairing and the remainder on the original
labels. Only after averaging the signed prices do we bound the two errors
supported on the treated slabs.
-/

@[expose] public section
namespace SFM.SlabSlack
open Finset Slab Posterior Competitor Transport Widths
noncomputable section

variable {α ι σ β F J : Type*}

/-- Extend an atom potential by zero at the balancing dummy. -/
def augment (z : ι → ℝ) : Option ι → ℝ
  | none => 0
  | some i => z i

variable [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
  [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β} {s : Scale ι} {p : α → ℝ}

def shift (D : Layout α ι σ) (p c : α → ℝ) (i : ι) :=
  p (D.leader i) - c (D.leader i)

def exterior (D : Layout α ι σ) (p : α → ℝ) (X : Finset α) (b : α → ℝ) :=
  ∑ i, totals D.A b i * (p (D.leader i) - bit X (D.leader i))

/-- The exact three-term decomposition of the shifted pairing. -/
theorem shifted_split (V : Visit D r) (p c b : α → ℝ) :
    shiftedPair D.A b c (shift D p c) V.X =
      exterior D p V.X b + internal D b (V.centered p) + internal D b (c - p) := by
  rw [internal, internal, D.sum_atoms (fun x => b x * D.contrast (V.centered p) x),
    D.sum_atoms (fun x => b x * D.contrast (c - p) x), exterior, ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [totals, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  simp only [Layout.contrast, Visit.centered, D.same i x hx, shift, Pi.sub_apply]
  ring

def owner (D : Layout α ι σ) (x : α) : ι :=
  ((mem_cover_iff D.A D.order x).mp (D.full.symm ▸ mem_univ x)).choose

theorem owner_mem (D : Layout α ι σ) (x : α) : x ∈ D.A (owner D x) :=
  ((mem_cover_iff D.A D.order x).mp (D.full.symm ▸ mem_univ x)).choose_spec.2

theorem owner_eq {x : α} {i : ι} (hx : x ∈ D.A i) : owner D x = i := by
  by_contra hn
  exact disjoint_left.mp ((partition_of_perm D (.refl _)).separate _ _ hn) (owner_mem D x) hx

variable [Fintype σ]

/-- Public geometry for a fixed setting. The cost for the transport reserve
may be larger than the cost used in the measured scale. The tilted remainder
uses the former. -/
structure Geometry (D : Layout α ι σ) (s : Scale ι) (p : α → ℝ)
    (F : Type*) [Fintype F] [Nonempty F] where
  d : ℕ
  length : D.order.length ≤ 2 ^ d
  metric : ι → ι → ℝ
  pseudo : Layers.IsPseudometric metric
  fields : F → ι → ℝ
  distortion : ℝ
  distortion_ge : 1 ≤ distortion
  separates : ∀ i j, metric i j ≤
    distortion * univ.sup' univ_nonempty (fun k => |fields k i - fields k j|)
  radius : ℝ
  positive : 0 < radius
  radius_le : radius ≤ (128 * distortion * (Fintype.card F : ℝ) ^ 3)⁻¹
  η : ℝ
  slope : 0 ≤ η
  radix : Radix.allowance ι F * η ≤ radius
  c : α → ℝ
  a : ι → ℝ
  u : ι → ℝ
  ordered : ∀ i, a i ≤ u i
  contains : ∀ i, ∀ x ∈ D.A i, a i ≤ c x ∧ c x ≤ u i
  lower : ∀ i, 0 ≤ a i
  upper : ∀ i, u i ≤ 1
  q' : ι → ℝ
  C : ℝ
  nonneg : 0 ≤ C
  mid : σ → ℝ
  lo : σ → ℝ
  hi : σ → ℝ
  ranges : RangeOrder (preceding D) (including D) a u q' C mid lo hi
  span : ∀ z, hi z - lo z ≤ 2 * s.w
  rounding : ∀ i j, |(q' - D.q) i - (q' - D.q) j| ≤ η * metric i j
  boundary : σ × Bool → ℝ
  guards : Guards D.A a u (slabEndpoint D) boundary s.g₀
  cost : Option ι → Option ι → ℝ
  ε : ℝ
  τ : ℝ
  reserve : ReserveGeometry metric cost D.q a u (shift D p c)
    (fun i => D.leader i ∈ D.treated) η ε τ s.w s.g₀ s.κ
  inside : ∀ x ∈ D.treated, |q' (owner D x) - c x| ≤ 2 * s.w
  outside : ∀ x ∉ D.treated, q' (owner D x) = c x
  contrastError : ℝ
  contrast_nn : 0 ≤ contrastError
  contrast : ∀ x ∈ D.treated, |D.contrast (c - p) x| ≤ contrastError
  lip : ℝ
  lip_nn : 0 ≤ lip
  transport : ∀ i j, |augment (D.q - q' - shift D p c) i -
    augment (D.q - q' - shift D p c) j| ≤ lip * cost i j

def slack (V : Visit D r) (b : α → ℝ) := V.f V.X - ∑ x ∈ V.X, b x

def orderLoss (V : Visit D r) (b : α → ℝ) :=
  loss (table D.A V.f) D.q (totals D.A b)

def endpoints (V : Visit D r) := ∑ z, V.endpointCost z

def slabBudget (s : Scale ι) (V : Visit D r) := s.w * ∑ z, V.L z

variable [Fintype F] [Nonempty F]

namespace Geometry
variable (G : Geometry D s p F)

def energy (V : Visit D r) := ∑ k, centeredWidth (table D.A V.f) D.q (G.fields k)

def spanCost (V : Visit D r) := ∑ z, (G.hi z - G.lo z) * V.L z

def payment (b : α → ℝ) := W G.cost (balanced (totals D.A b))

def midpoint (x : α) := G.q' (owner D x) - G.c x

def midpointPair (b : α → ℝ) := ∑ x, b x * G.midpoint x

theorem payment_nonneg (b : α → ℝ) : 0 ≤ G.payment b :=
  W_nonneg G.reserve.nonneg (balanced_total _)

theorem span_le (V : Visit D r) : G.spanCost V ≤ 2 * slabBudget s V := by
  rw [slabBudget, ← mul_assoc, mul_sum]
  exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (G.span z) (V.width_nonneg z)

theorem from_fields [DecidableEq F] (V : Visit D r) :
    Support (table D.A V.f) G.metric D.q V.g G.η (G.energy V) (G.energy V) :=
  Radix.support V G.pseudo G.fields G.distortion_ge G.separates G.positive G.radius_le
    G.slope G.radix

/-- Split the exact remainder into a midpoint term on the treated labels
and an atom potential charged at the full augmented transport cost. -/
theorem remainder_bound (b : α → ℝ) :
    remainder D.A b G.c (shift D p G.c) D.q ≤ G.midpointPair b + G.lip * G.payment b := by
  let h := D.q - G.q' - shift D p G.c
  have ht : (∑ i, h i * totals D.A b i) ≤ G.lip * G.payment b := by
    have hp := dot_le_mul_W G.reserve.nonneg (balanced_total (totals D.A b)) G.lip_nn G.transport
    rw [Fintype.sum_option] at hp
    simpa only [h, payment, augment, balanced, zero_mul, zero_add] using hp
  apply le_trans (le_of_eq ?_) (add_le_add le_rfl ht)
  rw [midpointPair, D.sum_atoms, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [totals, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  simp only [h, Pi.sub_apply, midpoint, owner_eq hx]
  ring

end Geometry

/-- A finite law. Activations and posterior inputs use separate laws. -/
structure Law (J : Type*) where
  support : Finset J
  prob : J → ℝ
  nonneg : ∀ j ∈ support, 0 ≤ prob j
  mass : ∑ j ∈ support, prob j = 1

namespace Law
variable (μ : Law J)

def mean (z : J → ℝ) := ∑ j ∈ μ.support, μ.prob j * z j

theorem mono {f g : J → ℝ} (h : ∀ j ∈ μ.support, f j ≤ g j) : μ.mean f ≤ μ.mean g :=
  sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (h j hj) (μ.nonneg j hj)

theorem mean_add (f g : J → ℝ) : μ.mean (fun j => f j + g j) = μ.mean f + μ.mean g := by
  simp only [mean, mul_add, sum_add_distrib]

theorem mean_mul (c : ℝ) (f : J → ℝ) : μ.mean (fun j => c * f j) = c * μ.mean f := by
  rw [mean, mean, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem mean_const (c : ℝ) : μ.mean (fun _ => c) = c := by
  rw [mean, ← sum_mul, μ.mass, one_mul]

def vector (b : J → α → ℝ) := average μ.support μ.prob b

omit [Fintype α] [DecidableEq α] in
theorem sum_vector (b : J → α → ℝ) (T : Finset α) (z : α → ℝ) :
    μ.mean (fun j => ∑ x ∈ T, b j x * z x) = ∑ x ∈ T, μ.vector b x * z x := by
  simp only [mean, vector, average, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

omit [Fintype σ] in
theorem exterior_vector (D : Layout α ι σ) (b : J → α → ℝ) (p : α → ℝ) (X : Finset α) :
    μ.mean (fun j => exterior D p X (b j)) = exterior D p X (μ.vector b) := by
  have he (u : α → ℝ) :
      exterior D p X u = ∑ x, u x * (p (D.rep x) - bit X (D.rep x)) :=
    (D.rep_pair u (fun x => p x - bit X x)).symm
  simp_rw [he]
  exact μ.sum_vector b _ _

end Law

private theorem combine_order {Δ g E κ T Γ S R t ℓ C J' spans L H : ℝ}
    (hslack : 0 ≤ Δ) (hpay : 0 ≤ T) (ht : 0 ≤ t) (hsmall : t * L ≤ κ / 4)
    (hres : Δ + g / 2 * E + κ / 2 * T ≤
      S + H * (baseBudget C J' J' ℓ spans + shiftCharge J' J' ℓ / 2))
    (hid : Γ + Δ = ℓ + S + R) {m : ℝ} (hrem : R ≤ m + L * T) :
    Δ + g / 2 * E + κ / 4 * T + t * Γ ≤
      (1 + t) * S + t * m + (H * (2 * C + 1 / 2) + t) * ℓ +
        H * (3 * C + 3 / 2) * J' + H * spans := by
  unfold baseBudget shiftCharge at hres
  linarith only [hres, congrArg (fun x => t * x) hid,
    mul_le_mul_of_nonneg_left hrem ht, mul_nonneg ht hslack, mul_le_mul_of_nonneg_right hsmall hpay]

namespace Geometry
variable (G : Geometry D s p F)

def multiplier : ℝ := 4 * ((G.d : ℝ) + 1)

def lossRate (t : ℝ) := G.multiplier * (2 * G.C + 1 / 2) + t

def fieldRate := G.multiplier * (3 * G.C + 3 / 2)

def tariff (t L : ℝ) := (G.lossRate t + G.fieldRate) * L + 2 * G.multiplier

def internalRate (t : ℝ) := (1 + t) * G.contrastError + t * (2 * s.w)

theorem multiplier_nn : 0 ≤ G.multiplier := by unfold multiplier; positivity

theorem lossRate_nn {t : ℝ} (ht : 0 ≤ t) : 0 ≤ G.lossRate t :=
  add_nonneg (mul_nonneg G.multiplier_nn (by linarith only [G.nonneg])) ht

theorem fieldRate_nn : 0 ≤ G.fieldRate :=
  mul_nonneg G.multiplier_nn (by linarith only [G.nonneg])

theorem internalRate_nn {t : ℝ} (ht : 0 ≤ t) : 0 ≤ G.internalRate t :=
  add_nonneg (mul_nonneg (add_nonneg zero_le_one ht) G.contrast_nn)
    (mul_nonneg ht (mul_nonneg two_pos.le s.w_pos.le))

/-- Add the tilted identity to the actual reserve inequality. The dual
transport term absorbs the atom potential, leaving a quarter coefficient. -/
theorem tilted_order [DecidableEq F] (V : Visit D r) {l : List ι} {b : α → ℝ}
    (hl : l.Perm D.order) (hb : IsLift D.A r V.f b ∅ l)
    {t : ℝ} (ht : 0 ≤ t) (hsmall : t * G.lip ≤ s.κ / 4) :
    slack V b + s.g₀ / 2 * endpoints V + s.κ / 4 * G.payment b + t * V.gap ≤
      (1 + t) * (exterior D p V.X b + internal D b (V.centered p) + internal D b (G.c - p)) +
        t * G.midpointPair b + G.lossRate t * orderLoss V b +
        G.fieldRate * G.energy V + G.multiplier * G.spanCost V := by
  have hp := partition_of_perm D hl
  have hbase := lift_isBase D.A r V.submodular V.normalized (hp.pairwise D.A) hp.full hb
  have hδ : 0 ≤ slack V b := sub_nonneg.mpr (hbase.1 V.X)
  have hr := visit_reserve V hl hb (hl.length_eq.le.trans G.length) G.c (G.from_fields V)
    G.ranges G.ordered G.contains G.nonneg G.rounding G.lower G.upper G.guards G.reserve
  rw [← shifted_split V]
  exact combine_order hδ (G.payment_nonneg b) ht hsmall hr
    (visit_identity V b G.c (shift D p G.c)) (G.remainder_bound b)

theorem midpoint_mean (μ : Law J) (b : J → α → ℝ) :
    |μ.mean (fun j => G.midpointPair (b j))| ≤ Slab.norm (μ.vector b) D.treated * (2 * s.w) := by
  have he : μ.mean (fun j => G.midpointPair (b j)) =
      ∑ x ∈ D.treated, μ.vector b x * G.midpoint x := by
    unfold midpointPair
    rw [μ.sum_vector]
    symm
    apply sum_subset (subset_univ _)
    intro x _ hx
    rw [midpoint, G.outside x hx, sub_self, mul_zero]
  rw [he]
  exact pairing_bound _ _ _ G.inside

/-- Both the order loss and the field energy are allowed an input-dependent
budget `B`. Only the mean loss over activations is bounded. -/
theorem charge_bound (V : Visit D r) {t L B ℓ : ℝ} (ht : 0 ≤ t) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hℓ : ℓ ≤ L * B) (hJ : G.energy V ≤ L * B) :
    G.lossRate t * ℓ + G.fieldRate * G.energy V + G.multiplier * G.spanCost V ≤
      G.tariff t L * (B + slabBudget s V) := by
  have hs : 0 ≤ slabBudget s V :=
    mul_nonneg s.w_pos.le (sum_nonneg fun a _ => V.width_nonneg a)
  have hr := mul_nonneg (add_nonneg (G.lossRate_nn ht) G.fieldRate_nn) hL
  rw [tariff]
  linarith only [mul_le_mul_of_nonneg_left hℓ (G.lossRate_nn ht),
    mul_le_mul_of_nonneg_left hJ G.fieldRate_nn,
    mul_le_mul_of_nonneg_left (G.span_le V) G.multiplier_nn,
    mul_nonneg hr hs, mul_nonneg G.multiplier_nn hB]

end Geometry

/-- A finite law of signed pairs, leaving any missing probability at zero.
The scalar cap is a bound on the sampled coefficient before averaging. -/
def SignedMean (z : α → ℝ) (B : ℝ) : Prop :=
  ∃ (n : ℕ) (w : Fin n → ℝ) (x y : Fin n → α) (c : Fin n → ℝ),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) ≤ 1 ∧ (∀ i, |c i| ≤ B) ∧
      z = average univ w (fun i => signedPair (x i) (y i) (c i))

theorem SignedMean.bound {z : α → ℝ} {B : ℝ} (hz : SignedMean z B) (hB : 0 ≤ B) :
    Slab.norm z univ ≤ 2 * B := by
  obtain ⟨n, w, x, y, c, hw, ht, hc, rfl⟩ := hz
  exact signedMean_norm univ w x y c (fun i _ => hw i) ht hB (fun i _ => hc i)

/-- The treated-interval factor does not use the inverse of the transport floor. -/
def slabFactor (D : Layout α ι σ) (s : Scale ι) (R : ℝ) :=
  s.g₀⁻¹ + 2 * (D.depth : ℝ) * s.w⁻¹ + 2 * R

theorem measured_slab_bound (V : Visit D r) (s : Scale ι) {B M R : ℝ}
    (hB : 0 ≤ B) (hM : W s.cost (balanced V.g) ≤ M) (hR : 0 ≤ R) :
    V.total + 2 * (R * B) ≤ slabFactor D s R * V.theta s B M := by
  have hn := (W_nonneg s.nonneg (balanced_total V.g)).trans hM
  have hw := mul_nonneg s.w_pos.le (sum_nonneg fun z (_ : z ∈ univ) => V.width_nonneg z)
  have hg := mul_nonneg s.g₀_pos.le (sum_nonneg fun z (_ : z ∈ univ) => V.endpoint_nonneg z)
  have hm := mul_nonneg s.κ_pos.le hn
  have h₀ : B ≤ V.theta s B M := by rw [Visit.theta]; linarith only [hw, hg, hm]
  have ha : (∑ z, V.endpointCost z) ≤ s.g₀⁻¹ * V.theta s B M := by
    rw [le_inv_mul_iff₀ s.g₀_pos, Visit.theta]
    linarith only [hB, hw, hm]
  have hl : (∑ z, V.L z) ≤ s.w⁻¹ * V.theta s B M := by
    rw [le_inv_mul_iff₀ s.w_pos, Visit.theta]
    linarith only [hB, hg, hm]
  rw [V.total_eq, slabFactor]
  linarith only [ha, mul_le_mul_of_nonneg_left h₀ hR,
    mul_le_mul_of_nonneg_left hl (mul_nonneg (show (0 : ℝ) ≤ 2 from two_pos.le)
      (Nat.cast_nonneg D.depth))]

theorem treated_bound (V : Visit D r) (s : Scale ι) (μ : Law J) (b : J → α → ℝ)
    {N : ℕ} {B M R : ℝ} (hB : 0 ≤ B) (hM : W s.cost (balanced V.g) ≤ M)
    (hR : 0 ≤ R) (hz : 0 < V.theta s B M) (good : V.Retained) (htail : V.low.card ≤ N)
    (hchange : SignedMean (μ.vector b - V.b) (R * B)) :
    Slab.norm (μ.vector b) D.treated ≤ slabFactor D s R * V.theta s B M + 2 * N * V.gap := by
  have hc := hchange.bound (mul_nonneg hR hB)
  have hn := (V.averaged_norms μ.support μ.prob b μ.mass s hB hM good hz htail hc).1
  unfold Law.vector at *
  linarith only [hn, measured_slab_bound V s hB hM hR]

namespace Geometry
variable (G : Geometry D s p F)

/-- First average the order inequalities, then pay for the internal contrast
and midpoint errors using the norm of the averaged price. -/
theorem activation [DecidableEq F] (V : Visit D r) (μ : Law J)
    (π : J → List ι) (b : J → α → ℝ)
    (hπ : ∀ j ∈ μ.support, (π j).Perm D.order)
    (hb : ∀ j ∈ μ.support, IsLift D.A r V.f (b j) ∅ (π j))
    {t L B : ℝ} (ht : 0 ≤ t) (hsmall : t * G.lip ≤ s.κ / 4)
    (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hloss : μ.mean (fun j => orderLoss V (b j)) ≤ L * B)
    (hfields : G.energy V ≤ L * B) :
    V.activationSlack μ.support μ.prob b + s.g₀ / 2 * endpoints V +
        s.κ / 4 * μ.mean (fun j => G.payment (b j)) + t * V.gap ≤
      (1 + t) * (exterior D p V.X (μ.vector b) +
        μ.mean (fun j => internal D (b j) (V.centered p))) +
      G.internalRate t * Slab.norm (μ.vector b) D.treated +
      G.tariff t L * (B + slabBudget s V) := by
  have h := μ.mono (fun j hj => G.tilted_order V (hπ j hj) (hb j hj) ht hsmall)
  simp only [Law.mean_add, Law.mean_mul, Law.mean_const] at h
  rw [μ.exterior_vector] at h
  have hc : μ.mean (fun j => internal D (b j) (G.c - p)) ≤
      Slab.norm (μ.vector b) D.treated * G.contrastError :=
    (le_abs_self _).trans
      (average_internal_error D μ.support μ.prob b (G.c - p) G.contrast)
  have hm := (le_abs_self _).trans (G.midpoint_mean μ b)
  have hδ : μ.mean (fun j => slack V (b j)) = V.activationSlack μ.support μ.prob b := rfl
  rw [hδ] at h
  rw [internalRate]
  linarith only [h, mul_le_mul_of_nonneg_left hc (add_nonneg zero_le_one ht),
    mul_le_mul_of_nonneg_left hm ht, G.charge_bound V ht hL hB hloss hfields]

end Geometry

end
end SFM.SlabSlack
