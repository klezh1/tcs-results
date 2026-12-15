module

public import SFM.SlabLocalOrigin

/-!
# Paying once for installation

Half the birth allocation remains available after the slab measurements.
This check precedes the separate decisions to reject or continue, so
even a failed calibration has its full query bill covered.
-/

@[expose] public section
namespace SFM.Prior.Control.Installation
open Finset Budget RestrictionAudit InformationCost
open scoped Classical
noncomputable section

variable {n T t : ℕ} {Ω : Type} [Fintype Ω] {H : Ground n → Type}
    {s : Scale} {π : Input n Ω} {u : Node T Ω H} {D : Task T Ω H}
    {g : Ground n} (J : Installation D s π t u g)

def fee (s : Scale) := s.p 1 * s.p 31999936

theorem fee_ge (s : Scale) : 1 ≤ fee s := by
  rw [fee,s.mul,← s.pzero]
  exact s.mono (by decide)

theorem half (s : Scale) :
    s.p 31999682 + 1 ≤ 1 / 2 * fee s := by
  rw [fee,s.mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (s.step_le (show (31999682 : ℤ) < 1 + 31999936 by decide)) (by norm_num : (0:ℝ) ≤ 1/2))
  linarith only [FilterTail.scale_ge s (a := 31999682) (by decide)]

theorem duration (hs : s.n = n) {d : ℕ} (hd : (d : ℝ) ≤ s.p 31999682) :
    d+1+1 ≤ n^50 := by
  have hu : (((d+1 : ℕ) : ℝ)) < n := by
    rw [Nat.cast_add,Nat.cast_one,← hs,← s.unit]
    linarith only [hd,FilterTail.scale_ge s (a := 31999682) (by decide),
      s.step_le (show (31999682 : ℤ) < 32000000 by decide)]
  exact (Nat.cast_lt.mp hu).trans_le (Nat.le_self_pow (by decide : 50 ≠ 0) _)

variable {I K B : Type} [Fintype B] {M : Kernels.Menu (SetAt n) I K}
  {q : Proposal T Ω B H M} {l : Tape I B}

include J in
theorem reserve (hp : posted (q.finish π u l) = posted u + fee s)
    (hc : (q.plan.calls u l : ℝ) ≤ s.p 31999682 + 1) :
    ((q.finish π u l).paid.length : ℝ) + 1/2 * s.p 1 * s.p 31999936 ≤
      posted (q.finish π u l) := by
  rw [q.paid,Nat.cast_add,hp,mul_assoc]
  change _ + 1/2 * fee s ≤ _
  linarith only [hc,J.valid.1.2.1.balance,half s]

include J in
theorem accept (hs : q.supports π u l)
    (hp : posted (q.finish π u l) = posted u + fee s)
    (hc : (q.plan.calls u l : ℝ) ≤ s.p 31999682 + 1)
    (hq : fee s ≤ q.price s u)
    (hw : ∀ i, 0 < (q.finish π u l).weight i → 0 < u.weight i)
    (hn : ¬q.permanent) (hl : ¬q.leaving)
    (result :
      ((q.finish π u l).data.stage = .failed ∧
        (q.plan.passes u l → s.p 63999968 ≤ posted (q.finish π u l))) ∨
      (∃ a, (q.finish π u l).data.stage = .work g t (Epoch.start g Ω) a ∧
        posted (q.finish π u l) < s.p 63999968 ∧ D.record (q.finish π u l))) :
    Accepted (D.review s π) s π u q l := by
  let v := q.finish π u l
  have hb : (v.paid.length : ℝ) ≤ posted v := by
    refine le_trans (le_add_of_nonneg_right ?_) (J.reserve hp hc)
    exact mul_nonneg (mul_nonneg (by norm_num) (s.nn _)) (s.nn _)
  have hcost : posted v ≤ posted u + q.price s u := hp.trans_le (add_le_add le_rfl hq)
  have hdim : dimension u = g.size := by simp only [dimension,J.stage]
  have htime : (countdown s (D.review s π).hn (D.review s π).rank).progress u v := by
    refine .inr ⟨J.active,.inl ⟨?_,D.limit s π v⟩⟩
    change posted u + 1 ≤ posted v
    exact (add_le_add le_rfl (fee_ge s)).trans_eq hp.symm
  rcases result with ⟨hfail,hcap⟩ | ⟨a,hstart,hlive,hr⟩
  · change v.data.stage = _ at hfail
    have legal : Legal s π v := by
      refine ⟨hb,fun _ => ?_,?_,?_,?_⟩
      · simp [stopped,hfail]
      · intro _ he; rw [hfail] at he; cases he
      · intro _ he; rw [hfail] at he; rcases he with he|he <;> cases he
      · intro _ _ _ _ he; rw [hfail] at he; cases he
    refine ⟨legal,?_,fun _ ha hpc => (hpc.not_ge (hcap ha)).elim,htime,?_,?_,hcost⟩
    · change (D.review s π).extra v
      simp [Task.review,hfail]
    · exact no_work _ u v (fun _ _ _ _ e => by rw [hfail] at e; cases e)
    · change dimension v + _ ≤ _
      simp [hn,dimension,hfail]
  · change v.data.stage = _ at hstart
    have ht : t < v.data.past.time := by
      change t < (q.finish π u l).data.past.time
      rw [q.time,J.now,hs.1]
      exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
    have hg := (J.valid.1.2.1.retained g (.inr J.stage)).restrict hw
    have legal : Legal s π v := by
      refine ⟨hb,fun he => (hlive.not_ge he).elim,?_,?_,?_⟩
      · intro _ he; rw [hstart] at he; cases he
      · intro _ he; rw [hstart] at he; rcases he with he|he <;> cases he
      · intro _ _ _ _ he
        cases hstart.symm.trans he
        exact ⟨ht,hg,Epoch.start_valid _ _⟩
    refine ⟨legal,?_,?_,htime,?_,?_,hcost⟩
    · change (D.review s π).extra v
      simpa only [Task.review,hstart] using hr
    · intro _ _ _ he; change v.data.stage = _ at he; rw [hstart] at he; cases he
    · exact enter_work J.stage hl (J.now.symm ▸ hstart)
    · change dimension v + _ ≤ _
      rw [hdim]
      simp [dimension,hstart,hn]

end
end SFM.Prior.Control.Installation
