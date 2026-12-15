module
public import SFM.InformationCostGuardStation

/-!
# A deterministic suffix of queries after an adaptive policy

The most recent paid reply is carried through signals. If the policy
emits no query, this is exactly the initial common reply. The suffix
changes neither the answer distribution nor the signal allowance.
-/

@[expose] public section
namespace SFM.InformationCost.Guarded
open Finset Kernels Prior PolicyTrace MeasuredSample
open scoped Classical
noncomputable section

variable {Ω Code Q A R Z : Type} {S : List Q → Type}
    (P : Problem Ω Code Q A R Z S) (x : Ω)
    {h : List Q} {q a extra : ℕ}

def collect (z : Z) (h : List Q) : (l : List Q) → {d a : ℕ} →
    l.length ≤ d → Policy Q R Z S h d a
  | [], _, _, _ => .output z
  | _ :: _, 0, _, hc => False.elim (Nat.not_succ_le_zero _ hc)
  | u :: l, d+1, a, hc =>
    .query u (fun _ => collect z (u :: h) l (d := d) (a := a) (Nat.le_of_succ_le_succ hc))

theorem collect_mean (z : Z) (l h : List Q) (hl : l.length ≤ q) (g : Z → ℝ) :
    (trial P x (collect z h l (a := a) hl)).mean (fun r => g r.answer) = g z := by
  induction l generalizing q h with
  | nil => rw [collect,mean_output]
  | cons u l ih =>
    cases q with
    | zero => simp at hl
    | succ q =>
      rw [collect,mean_query]
      exact ih (u :: h) _

theorem collect_path (z : Z) (l h : List Q) (hl : l.length ≤ q)
    {w : Trace Q R Z S} (hw : Follows P x (collect z h l (a := a) hl) w) :
    l ⊆ addresses h w.log ∧ w.answer = z := by
  induction l generalizing q h w with
  | nil =>
    rw [collect] at hw
    cases hw
    exact ⟨by simp,rfl⟩
  | cons u l ih =>
    cases q with
    | zero => simp at hl
    | succ q =>
      rw [collect] at hw
      cases hw with
      | query _ _ ht =>
        obtain ⟨ht₁,ht₂⟩ := ih (u :: h) _ ht
        exact ⟨List.cons_subset.mpr ⟨mem_addresses (List.mem_cons_self ..) _,ht₁⟩,ht₂⟩

variable (more : R → List Q) (hlen : ∀ r, (more r).length ≤ extra)

def augment : {h : List Q} → {q a : ℕ} → R → Policy Q R Z S h q a →
    Policy Q R Z S h (extra+q) a
  | h, q, _, r, .output z =>
    collect z h (more r) ((hlen r).trans (Nat.le_add_right extra q))
  | _, _, _, _, .query u k => .query u (fun r => augment r (k r))
  | _, _, _, r, .signal s k => .signal s (fun b => augment r (k b))

theorem augment_mean (r : R) (p : Policy Q R Z S h q a) (g : Z → ℝ) :
    (trial P x (augment more hlen r p)).mean (fun t => g t.answer) =
      (trial P x p).mean (fun t => g t.answer) := by
  induction p generalizing r with
  | output z => rw [augment,collect_mean,mean_output]
  | query u k ih =>
    rw [augment,mean_query,mean_query]
    exact ih _ _
  | signal s k ih =>
    rw [augment,mean_signal,mean_signal]
    exact congrArg (mix _) (funext fun b => ih b r)

private theorem split_query (u : Q) (k : R → Policy Q R Z S (u :: h) q a)
    {w : Trace Q R Z S} (hw : Follows P x (.query u k) w) :
    ∃ t : Trace Q R Z S, w = t.prepend (.query u (reply P x (u :: h))) ∧
      Follows P x (k (reply P x (u :: h))) t := by
  cases hw with
  | query _ _ ht => exact ⟨_,rfl,ht⟩

private theorem split_signal (s : S h) (k : Bool → Policy Q R Z S h q a)
    {w : Trace Q R Z S} (hw : Follows P x (.signal s k) w) :
    ∃ (b : Bool) (t : Trace Q R Z S), w = t.prepend (.signal h s b) ∧
      Follows P x (k b) t := by
  cases hw with
  | signal _ _ b ht => exact ⟨b,_,rfl,ht⟩

theorem augment_path (p : Policy Q R Z S h q a)
    {w : Trace Q R Z S} (hw : Follows P x (augment more hlen (reply P x h) p) w) :
    ∃ v, Follows P x p v ∧ addresses h v.log ⊆ addresses h w.log ∧
      v.answer = w.answer ∧ more (reply P x (addresses h v.log)) ⊆ addresses h w.log := by
  induction p generalizing w with
  | @output h q a z =>
    rw [augment] at hw
    obtain ⟨hs,hz⟩ := collect_path P x z _ h _ hw
    exact ⟨_,.output z,fun _ he => mem_addresses he _,hz.symm,hs⟩
  | @query h q a u k ih =>
    change Follows P x (Policy.query (d := extra + q) u
      (fun r => augment more hlen r (k r))) w at hw
    obtain ⟨t,rfl,ht⟩ := split_query P x u (fun r => augment more hlen r (k r)) hw
    obtain ⟨v,hv,hs,hz,hq⟩ := ih _ ht
    exact ⟨_,.query u k hv,hs,hz,hq⟩
  | signal s k ih =>
    rw [augment] at hw
    obtain ⟨b,t,rfl,ht⟩ := split_signal P x s _ hw
    obtain ⟨v,hv,hs,hz,hq⟩ := ih b ht
    exact ⟨_,.signal s k b hv,hs,hz,hq⟩

end
end SFM.InformationCost.Guarded
