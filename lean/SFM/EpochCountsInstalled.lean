module

public import SFM.EpochCountsInstalledAt

/-!
# The posted installation bill on the actual prior program

An epoch is indexed only by its setup time, so the label type is allowed
to change between epochs. Positive charges are attributed to their own
setup and then to original labels of the growing support.
-/

@[expose] public section
namespace SFM.Prior.Control.Program
open Finset Budget Movement Resample RestrictionAudit InformationCost Information
open Ticks.History (matchingFactor)
open EpochCounts (Grid Slot decks)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι I J B : Type} [Fintype ι] [Fintype I] [Fintype B]
  {H : Ground n → Type} {s : Scale} {D : Grid s n} {ρ : Access D ι H}
  {M : Kernels.Menu (SetAt n) I J}
  {F : Program T ι B H M} {A : Review T ι H} {W : Task T ι H} {π : Input n ι}
  {a : Point ι (Reply I) B T} {t j k : ℕ} {u : Node T ι H}
  {g : Ground n} {b : ℕ} {E : Epoch g ι} {d : H g}

def tick (F : Program T ι B H M) (π : Input n ι) (a : Point ι (Reply I) B T)
    (price : Node T ι H → ℝ) (i : Fin T) :=
  Macro.charge price (read (P M) (F.run π) π i.val a)

namespace Valid

variable (v : F.Valid A s π) (c : F.Records A π ρ)
include v c

theorem posting (ha : 0 < (F.paths π).μ.p a) {price : Node T ι H → ℝ}
    (which : ∀ u, price u = (F u).installed ∨ price u = (F u).reset)
    (i : Fin T) (hi : 0 < F.tick π a price i) :
    ∃ g b, ∃ Q : F.Posting π a g b i.val, F.tick π a price i = price Q.node := by
  obtain ⟨r,hr,hp⟩ := Macro.boundary price hi
  have w : F.Here π a i.val r := ⟨ha,i.isLt.le,hr⟩
  have h := v.instructions w c i.isLt
  have hm : (F r).marking := by
    by_contra hn
    exact hp.not_ge ((which r).elim (fun e => e.trans_le (h.quiet hn).1)
      (fun e => e.trans_le (h.quiet hn).2))
  obtain ⟨g,b,E,d,he,_⟩ := h.charge hm
  refine ⟨g,b,⟨r,w,E,d,he,hm⟩,?_⟩
  unfold tick
  rw [hr]
  rfl

theorem installs_by_birth (hn' : 2 ≤ n) (hn : s.n = (n:ℝ))
    (hm : (matchingFactor n : ℝ)^4 ≤ s.p 1) (f : Fin T → ℝ) (b : ℕ) :
    ∑ i : Fin T with (0 < f i ∧ ∃ g, ∃ Q : F.Posting π a g b i.val,
         f i = (F Q.node).installed), f i ≤
      s.p 1000 * ∑ k, EpochCounts.Levels.atBirth ((F.table π).run (labels π) D hn) k a b := by
  let S := univ.filter (fun i : Fin T => 0 < f i ∧ ∃ g, ∃ Q : F.Posting π a g b i.val,
    f i = (F Q.node).installed)
  change ∑ i ∈ S, f i ≤ _
  rcases S.eq_empty_or_nonempty with h|⟨i,hi⟩
  · rw [h,sum_empty]
    exact mul_nonneg (s.nn _) (sum_nonneg fun _ _ => Nat.cast_nonneg _)
  obtain ⟨g,Q,_⟩ := (mem_filter.mp hi).2.2
  have hh (j : S) : ∃ R : F.Posting π a g b j.val.val, f j.val = (F R.node).installed := by
    obtain ⟨g',R,he⟩ := (mem_filter.mp j.property).2.2
    obtain rfl := Q.ground v R
    exact ⟨R,he⟩
  choose posts hp using hh
  have ht : Function.Injective (fun j : S => j.val.val) :=
    fun _ _ h => Subtype.ext (Fin.ext h)
  rw [← sum_attach]
  refine le_trans ?_ (v.same_birth c hn ht posts Q hn' hm)
  exact le_of_eq (sum_congr rfl (fun i _ => hp i))

theorem installed_cost (hn' : 2 ≤ n) (hn : s.n = (n:ℝ))
    (hm : (matchingFactor n : ℝ)^4 ≤ s.p 1) :
    F.average π F.meter.installed ≤ s.p 63776000 := by
  let L := (F.table π).run (labels π) D hn
  apply EpochCounts.installations L (sizes D hn hm)
  intro a ha
  let f := F.tick π a F.meter.installed
  let belongs := fun b (i : Fin T) => 0 < f i ∧ ∃ g, ∃ Q : F.Posting π a g b i.val,
    f i = (F Q.node).installed
  change ∑ i : Fin T, f i ≤ _
  refine le_trans (b := ∑ b ∈ range (T+1), ∑ i with belongs b i, f i) ?_ ?_
  · simp only [sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun i _ => ?_
    have h (b : ℕ) (_ : b ∈ range (T+1)) : 0 ≤ if belongs b i then f i else 0 := by
      split
      · next h => exact h.1.le
      · exact le_rfl
    rcases le_or_gt (f i) 0 with hi|hi
    · exact hi.trans (sum_nonneg h)
    obtain ⟨g,b,Q,he⟩ := v.posting c ha (price := F.meter.installed)
      (fun _ => Or.inl rfl) i hi
    have hb : b ∈ range (T+1) := mem_range.mpr
      ((Q.later v).trans (i.isLt.trans (Nat.lt_succ_self T)))
    exact (ite_eq_left (show belongs b i from ⟨hi,g,Q,he⟩)).symm.trans_le (single_le_sum h hb)
  · apply le_trans (sum_le_sum fun b _ => v.installs_by_birth (a := a) c hn' hn hm f b)
    rw [← mul_sum,sum_comm]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun k _ =>
      EpochCounts.Levels.local_total L k a) (s.nn _)

end Valid
end
end SFM.Prior.Control.Program
