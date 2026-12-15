module

public import SFM.RestrictionAuditSigned
public import SFM.RestrictionAuditGrid
public import SFM.PriceTransportTest

/-!
# Precision of the exterior price record

A positive off-diagonal pair has controlled price because the transport
metric separates its endpoints. On the diagonal no lower bound on the
distance is needed. The sole public record is the finite experiment word.
-/

@[expose] public section
namespace SFM.RestrictionAudit.Signed
open Finset Slab PriceTransport Resample Kernels FiniteMenu
open scoped Classical
noncomputable section

variable {Ω ι W Q : Type} [Fintype W] [Fintype Q] {ν : SlabSlack.Law Ω}
    {P : Signed Ω (Option ι) W} {θ : Ω → ℝ} {s : Budget.Scale} {n : ℕ}
    {F G : Finset (Form Q)} {x : Ω → Q → ℝ}

def Paid (P : Signed Ω (Option ι) W) (ν : SlabSlack.Law Ω) (θ : Ω → ℝ)
    (F G : Finset (Form Q)) (x : Ω → Q → ℝ) : Prop :=
  ∀ o ∈ ν.support, ∀ u ∈ ν.support, ∀ w,
    0 < (P.law o).p w → 0 < (P.law u).p w →
    ∃ h a b, a ∈ F ∧ b ∈ F ∧ Form.Supported a h ∧ Form.Supported b h ∧
      observe G (x o) h = observe G (x u) h ∧
      Form.eval a (x o) = P.coeff o w ∧ Form.eval a (x u) = P.coeff u w ∧
      Form.eval b (x o) = θ o ∧ Form.eval b (x u) = θ u

variable (t : Slab.Scale ι)

omit [Fintype Q] in
private theorem coeff_range (hn : s.n = n) (hδ : s.p (-32000321) ≤ t.δ)
    {a b : ℝ} (hb : 0 < b) {i j : Option ι} (hij : i ≠ j)
    (h : |a| * t.cost i j ≤ s.p 1025 * b) :
    |a / b| ≤ ((n ^ 10 : ℕ) : ℝ) := by
  have hd := (hδ.trans (by linarith only [t.δ_pos] : t.δ ≤ 2 * t.δ)).trans (t.separated i j hij)
  have he : s.p 1025 ≤ ((n ^ 10 : ℕ) : ℝ) * s.p (-32000321) := by
    rw [Nat.cast_pow, ← hn, ← InternalPrice.Rates.power, s.mul]
    exact s.mono (by decide)
  rw [abs_div, abs_of_pos hb, div_le_iff₀ hb]
  apply le_of_mul_le_mul_right _ (s.positive (-32000321))
  rw [mul_right_comm _ b]
  exact (mul_le_mul_of_nonneg_left hd (abs_nonneg a)).trans
    (h.trans (mul_le_mul_of_nonneg_right he hb.le))

omit [Fintype Q] in
private theorem precision (hn : s.n = n) : 1 / ((n ^ 202 : ℕ) : ℝ) ≤ s.p (-640000000) := by
  rw [Nat.cast_pow, ← hn, ← InternalPrice.Rates.power, div_le_iff₀ (s.positive _),
    s.mul, ← s.pzero]
  exact s.mono (by decide)

theorem Paid.oscillation (hp : P.Paid ν θ F G x)
    (hn : s.n = n) (hg : grid F (n ^ 10) (n ^ 202) ⊆ G)
    (hδ : s.p (-32000321) ≤ t.δ) (hθ : ∀ o ∈ ν.support, 0 < θ o)
    (hc : ∀ o ∈ ν.support, ∀ w, 0 < (P.law o).p w →
      |P.coeff o w| * t.cost (P.ends w).1 (P.ends w).2 ≤ s.p 1025 * θ o)
    (o : Ω) (ho : o ∈ ν.support) (u : Ω) (hu : u ∈ ν.support)
    (w : W) (hw : 0 < (P.law o).p w) (hv : 0 < (P.law u).p w) :
    |P.adjust o w / θ o - P.adjust u w / θ u| ≤ s.p (-640000000) := by
  by_cases he : (P.ends w).1 = (P.ends w).2
  · simp [adjust, he, s.nn]
  simp only [adjust, hw.ne', hv.ne', he, or_self, ↓reduceIte]
  obtain ⟨h,a,b,ha,hb,sa,sb,hs,ea,ea',eb,eb'⟩ := hp o ho u hu w hw hv
  have hn' : 0 < n := Nat.cast_pos (α := ℝ) |>.mp (hn ▸ zero_lt_one.trans_le s.one_le)
  rw [← ea, ← ea', ← eb, ← eb']
  refine (ratio_distance hg ha hb sa sb hs (pow_pos hn' _) ?_ ?_ ?_).trans (precision hn)
  · rw [eb]; exact hθ o ho
  · rw [ea, eb]; exact coeff_range t hn hδ (hθ o ho) he (hc o ho w hw)
  · rw [ea', eb']; exact coeff_range t hn hδ (hθ u hu) he (hc u hu w hv)

theorem Paid.resolution [DecidableEq ι] (hp : P.Paid ν θ F G x)
    (hn : s.n = n) (hg : grid F (n ^ 10) (n ^ 202) ⊆ G)
    (hδ : s.p (-32000321) ≤ t.δ) (hθ : ∀ o ∈ ν.support, 0 < θ o)
    (hc : ∀ o ∈ ν.support, ∀ w, 0 < (P.law o).p w →
      |P.coeff o w| * t.cost (P.ends w).1 (P.ends w).2 ≤ s.p 1025 * θ o)
    (a b : (P.draw.signal (P.valid ν) θ).State)
    (ha : 0 < (P.draw.signal (P.valid ν) θ).joint.p a)
    (hb : 0 < (P.draw.signal (P.valid ν) θ).joint.p b)
    (he : P.draw.record a.1 a.2 = P.draw.record b.1 b.2) :
    P.draw.left a.1 a.2 = P.draw.left b.1 b.2 ∧
    P.draw.right a.1 a.2 = P.draw.right b.1 b.2 ∧
    |P.draw.coeff a.1 a.2 / θ a.1 - P.draw.coeff b.1 b.2 / θ b.1| ≤ s.p (-640000000) := by
  rcases a with ⟨o,j⟩
  rcases b with ⟨u,k⟩
  have hjk : j = k :=
    (Fintype.equivFin W).symm.injective ((Fintype.equivFin W).injective (Fin.ext he))
  subst k
  refine ⟨rfl,rfl,hp.oscillation t hn hg hδ hθ hc o o.property u u.property
    ((Fintype.equivFin W).symm j) ?_ ?_⟩
  · exact pos_of_mul_pos_right ha (ν.nonneg _ o.property)
  · exact pos_of_mul_pos_right hb (ν.nonneg _ u.property)

end
end SFM.RestrictionAudit.Signed
