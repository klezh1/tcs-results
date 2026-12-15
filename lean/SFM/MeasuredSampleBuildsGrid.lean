module

public import SFM.MeasuredSampleBuilds
public import SFM.MeasuredSample

/-!
# Reusing the grid policy inside measured continuations

A paid sign vector can be recovered at the end of a policy from its
launch vector and the most recent reply in its physical log. This lets
a continuation branch on entries acquired by a previous stage.
-/

@[expose] public section
namespace SFM.MeasuredSample

open Finset Kernels PolicyTrace FiniteMenu.Simulation Interleave
open scoped Classical
noncomputable section

section Refresh

variable {Q I J Y Z : Type} [Fintype Q] {h : List Q} {q b d H : ℕ}
    (M : Menu Q I J)

def refresh (M : Menu Q I J) (r : Menu.Signs I) : Log M → Menu.Signs I
  | [] => r
  | .query _ a :: l => refresh M a l
  | .signal _ _ _ :: l => refresh M r l

/-- The continuation's expected payoff need only be correct when it
receives the actual sign vector for its final history. -/
theorem payoff_bind_observe (x : Q → ℝ) (g : Y → ℝ) (p : Tree M Z h q b)
    (k : (l : Log M) → Z → Tree M Y (addresses h l) d H)
    (v : Z → ℝ) (hv : ∀ l, refresh M (M.restrictSigns h (M.signs x)) l =
        M.restrictSigns (addresses h l) (M.signs x) →
      ∀ z, payoff M x g (k l z) = v z) :
    payoff M x g (bind p k) = payoff M x v p := by
  induction p with
  | @output h q b z =>
    rw [bind, payoff]
    exact (payoff_widen M x g (k [] z) (Nat.le_add_right d q) (Nat.le_add_right H b)).trans
      (hv [] rfl z)
  | @query h _ _ a next ih =>
    rw [bind, payoff, payoff]
    let r := M.restrictSigns (a :: h) (M.signs x)
    exact ih r (fun l z => k (.query a r :: l) z) (fun l he => hv (.query a r :: l) he)
  | @signal h _ _ s next ih =>
    rw [bind, payoff, payoff]
    apply congrArg (mix _)
    funext u
    exact ih u (fun l z => k (.signal h s u :: l) z) (fun l he => hv (.signal h s u :: l) he)

end Refresh

variable {α ι Z : Type} [Fintype α] [DecidableEq α]
    {h : History α} {q : ℕ}

theorem Builds.of_policy [Fintype Z] {p : Table α → SampleGrid.Program α Z}
    (hp : Compiles h q (discrete α Z) (fun f g => SampleGrid.Program.mean f g (p f))) :
    Builds h q Fixed p := by
  intro β D d K hk
  have hc (z : Z) : Compiles h d D (K z) := hk h (List.Subset.refl h) _ ⟨z, rfl⟩
  obtain ⟨F, b, hF⟩ := Compiles.family hc
  obtain ⟨E, e, hE⟩ := hp
  rw [Nat.add_comm q d]
  refine ⟨F ∪ E, b+e, fun G hG l hl => ?_⟩
  obtain ⟨hF', hE'⟩ := union_subset_iff.mp hG
  obtain ⟨s, _, hs⟩ := hE G hE' l hl
  let M := FiniteMenu.menu G
  choose a sa ha using fun (t : Log M) z =>
    hF z G hF' (addresses l t) (fun {_} hq => mem_addresses (hl hq) t)
  let k := fun (r : Menu.Signs ↥G) (t : Log M) (z : Z) => a t z (refresh M r t)
  refine ⟨fun r => MeasuredSample.bind (s r) (k r), fun r => ?_, fun f hf g => ?_⟩
  · exact Safe.bind _ _ fun t z => sa t z _
  · refine (payoff_bind_observe M f _ (s _) (k _) (fun z => K z f g) ?_).trans
      (hs f hf (fun z => K z f g))
    intro t he z
    exact (congrArg (fun r => payoff M f (fun c => g (D.eval f c)) (a t z r)) he).trans
      (ha t z f hf g)

omit [Fintype α] [DecidableEq α] in
theorem Safe.discrete {R : Type} {S : History α → Type} {b : ℕ}
    (p : Policy (Finset α) R Z S h q b) : Safe (MeasuredSample.discrete α Z).paid p := by
  change Safe (fun (_ : History α) (_ : Z) => True) p
  induction p with
  | output z => rw [Safe]; exact True.intro
  | query _ _ ih => rw [Safe]; exact ih
  | signal _ _ ih => rw [Safe]; exact ih

/-- The cell sampler can be placed in front of any measured stage. -/
theorem Builds.grid [Fintype ι] (A : ι → Finset α) (P : Finset α) {u v : List ι}
    (hd : Disjoint (cover A u) (cover A v)) :
    Builds h (4 * SampleGrid.depth u v + 4) Fixed
      (fun _ => SampleGrid.sample A P u v) := by
  apply Builds.of_policy
  refine ⟨rectForms α, SampleGrid.depth u v, fun G hG l _ =>
    ⟨fun _ => sample A hG P u v l, ?_, fun f hf g => sample_eq A hG g hf P hd l⟩⟩
  exact fun _ => Safe.discrete _

end
end SFM.MeasuredSample
