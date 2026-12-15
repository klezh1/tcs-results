module

public import SFM.PriorGuardCost
public import SFM.InformationCostMacroTests

/-!
# Telescoping charges across committed batches

A launch can be charged once even if the observations inside it alter
the public posterior. Signed price increments are allowed. For example,
a permanent restriction has charge minus one against the dimension.
-/

@[expose] public section
namespace SFM.InformationCost.Macro
open Finset Prior Movement Budget
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y ι B σ τ : Type} {S : List Q → Type}
    [Fintype B] [Fintype ι] {T t : ℕ}
    (P : Kernels.Problem Ω Code Q A R Y S) (M : Macro ι Q R Y B σ τ S)
    (π : Kernels.Law Ω ι) (z : σ)

variable (I : ℕ → State ι Q σ → Prop) (V price : State ι Q σ → ℝ)

/-- Check an increment at a complete boundary. This includes the
outcome where a virtual guard fails. -/
def increments (T : ℕ) : Prop :=
  ∀ t, t < T → ∀ r, I t r → ∀ hr : r.positive, ∀ l : List (Letter R B),
    l.length = (M.offer r hr).length → ((M.offer r hr).finish P π.sample r l).positive →
    V ((M.offer r hr).finish P π.sample r l) ≤ V r + price r

def below (b : ℝ) (_ : ℕ) (r : State ι Q σ) := V r ≤ b

theorem bank {b : ℝ} (h : M.maintains P π.sample False I T)
    (pay : M.increments P π I V price T) (ht : t < T)
    (u : State ι Q (Mode ι Q R Y B σ τ S)) (hu : u.positive)
    (hi : certified P π.sample False I T t u)
    (hb : certified P π.sample False (below V b) T t u)
    (e : Letter R B) (hp : (((M.rule P π.sample).step u).advance P π.sample e).positive) :
    certified P π.sample False (below V (b + charge price u)) T (t+1)
      (((M.rule P π.sample).step u).advance P π.sample e) := by
  refine M.advance_sound P π.sample False _ u hu ?_ e (fun f => f.elim) hp
  rcases u with ⟨d,paid,w⟩
  cases d with
  | busy p =>
    change p.sound P π.sample False (below V (b + 0)) T t _
    rw [add_zero]
    exact hb
  | ready a =>
    let r : State ι Q σ := ⟨a,paid,w⟩
    refine ⟨(h t ht r hi hu).1, ?_⟩
    intro l hl _ hp'
    exact (pay t ht r hi hu l hl hp').trans (add_le_add_left (show V r ≤ b from hb) _)

variable [Fintype R]

theorem account (initial : I 0 (State.initial π z))
    (h : M.maintains P π.sample False I T) (pay : M.increments P π I V price T)
    (a : Point ι R B T) (ha : 0 < (M.history P π z T).μ.p a) (ht : t ≤ T) :
    certified P π.sample False (below V (V (State.initial π z) +
      ∑ i ∈ range t, charge price (M.node P π z T i a))) T t (M.node P π z T t a) := by
  induction t with
  | zero =>
    rw [sum_range_zero, add_zero]
    exact (le_refl (V (State.initial π z)))
  | succ t ih =>
    let L := List.ofFn a.2
    let F := M.rule P π.sample
    let u := M.node P π z T t a
    have he : t < L.length := by simpa [L] using (show t < T from ht)
    have hu : u.positive := F.read_positive P π (.ready z) a (Nat.le_of_lt ht) ha
    have hi := M.invariant P False I π z initial h (L.take t)
      (by simp [L]) hu (fun f => f.elim)
    rw [List.length_take, min_eq_left he.le] at hi
    have hh : M.node P π z T (t+1) a = ((F.step u).advance P π.sample L[t]) := by
      change F.read P π (.ready z) (L.take (t+1)) = _
      rw [List.take_succ_eq_append_getElem he, Rule.read_snoc]
      rfl
    have hp : (M.node P π z T (t+1) a).positive := F.read_positive P π (.ready z) a ht ha
    rw [hh] at hp
    rw [sum_range_succ, ← add_assoc, hh]
    exact M.bank P π I V price h pay ht u hu hi (ih (Nat.le_of_lt ht)) _ hp

theorem telescope (initial : I 0 (State.initial π z))
    (h : M.maintains P π.sample False I T) (pay : M.increments P π I V price T)
    (a : Point ι R B T) (ha : 0 < (M.history P π z T).μ.p a)
    (r : State ι Q σ) (hr : M.here P π z (List.ofFn a.2) = start r) :
    V r ≤ V (State.initial π z) + M.total P π z T price a := by
  have hb := M.account P π z I V price initial h pay a ha (le_refl T)
  have he : M.node P π z T T a = start r := by
    unfold node
    rw [List.take_of_length_le (by simp)]
    exact hr
  rw [he] at hb
  rw [total, Fin.sum_univ_eq_sum_range (fun i => charge price (M.node P π z T i a))]
  exact hb

end
end SFM.InformationCost.Macro
