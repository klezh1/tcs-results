module

public import SFM.SlabLocalLotteryMean

/-!
# Exact risk of the public lottery

The terminal rejection probability averages over the true joint law
of the prior row and the disclosed draw. The draw can index a decoded
object living in a higher universe. That object never has to be stored
as a machine letter.
-/

@[expose] public section
namespace SFM.SlabLocal.Lottery
open Finset Prior InformationCost Movement RelativeGain
open scoped Classical
noncomputable section

variable {X : Type*} {μ : SlabSlack.Law X} {K : ℕ}
    {Ω Code Q A R Y ι σ α : Type} {S : List Q → Type} [Fintype ι] [Fintype R]
    (P : Kernels.Problem Ω Code Q A R Y S) (x : ι → Ω)
    (L : FiniteMenu.Lottery μ K) (ask : X → List Q) (q : ℕ)
    (r : R) (y : Y) (check : Fin K → R → ι → Prop)
    (close : Fin K → R → σ) (backup : σ)
    (hq : ∀ z ∈ μ.support, (ask z).length = q)
    (u : State ι Q α) (hu : u.positive)
    (hr : ∀ j, 0 < u.weight j → r = PolicyTrace.reply P (x j) u.paid)

local notation "p₀" => (stage S L ask q r y check close backup)

include hq hr in
theorem rejection_eq :
    Guard.rejection P x p₀ (repack u backup) hu =
      Movement.avg (u.rows hu) (fun j => ∑ i, L.law.p i *
        Movement.flag (fun k => ¬check k
          (PolicyTrace.reply P (x j) (Repair.post (ask (L.decode k)) u.paid)) j) i) := by
  unfold Guard.rejection
  rw [stage,Plan.universal_trial]
  simp only [Movement.prob,Movement.flag,Plan.universal_passes,Movement.avg,
    trialLaw,Point,Fintype.sum_prod_type,mul_assoc,← mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rcases (u.rows hu).nonneg j |>.eq_or_lt with hj|hj
  · change (u.rows hu).p j * _ = _
    rw [← hj,zero_mul,zero_mul]
  have he := row_mean P x L ask q r y check hq j u.paid
    (hr _ ((u.support hu _).mp hj)) (fun _ _ passed _ => if ¬passed then 1 else 0)
  refine congrArg ((u.rows hu).p j * ·) (Eq.trans ?_ (he.trans ?_))
  · refine sum_congr rfl fun i _ => ?_
    exact congrArg ((machine S L ask r y check).likelihood P x none u.paid j
      (List.ofFn i) * ·) (ite_congr rfl (fun _ => rfl) (fun _ => rfl))
  · refine sum_congr rfl fun i _ => ?_
    by_cases hk : check i (PolicyTrace.reply P (x j)
      (Repair.post (ask (L.decode i)) u.paid)) j <;> simp [hk]

include hq hr in
theorem rejection_le {δ : ℝ}
    (hb : ∀ j, 0 < u.weight j →
      (∑ i, L.law.p i * (if ¬check i (PolicyTrace.reply P (x j)
        (Repair.post (ask (L.decode i)) u.paid)) j then 1 else 0)) ≤ δ) :
    Guard.rejection P x p₀ (repack u backup) hu ≤ δ := by
  rw [rejection_eq P x L ask q r y check close backup hq u hu hr]
  refine le_trans ?_ (Movement.avg_const (u.rows hu) δ).le
  refine sum_le_sum fun j _ => ?_
  rcases ((u.rows hu).nonneg j).eq_or_lt with hj|hj
  · simp only [← hj,zero_mul,le_refl]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (hb _ ((u.support hu _).mp hj))) hj.le
  refine le_of_eq (sum_congr rfl fun i _ => ?_)
  by_cases he : check i (PolicyTrace.reply P (x j)
      (Repair.post (ask (L.decode i)) u.paid)) j <;> simp [Movement.flag,he]

end
end SFM.SlabLocal.Lottery
