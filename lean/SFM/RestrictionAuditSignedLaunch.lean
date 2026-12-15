module

public import SFM.RestrictionAuditSignedNode

/-!
# Launching a registered exterior sample

The potential is that of the ordinary word at the current history.
The sample is posted at the larger of one and its query count, which
also accommodates experiments with no new queries.
-/

@[expose] public section
namespace SFM.PriceTransport.Register
open Finset Slab SlabSlack MeasuredSample RestrictionAudit FiniteMenu Prior Prior.Control
open Kernels Movement RelativeGain
open scoped Classical
noncomputable section

def factors (s : Budget.Scale) : Factors :=
  ⟨s.p 800001,s.p 31232001,s.p 15872001,s.p 16128513,s.p 1,s.p 672000,
    s.nn _,s.nn _,s.nn _,s.nn _,s.nn _,s.nn _⟩

theorem bounds (s : Budget.Scale) : GeometryBound s (factors s) :=
  ⟨le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl⟩

variable {n m t T : ℕ} {s : Budget.Scale} {H : Ground n → Type}
    {α β σ J Ω : Type} [Fintype α] [Fintype σ] [Fintype Ω] [DecidableEq α] [LinearOrder β]
    {U : Finset (Finset (Fin t))} {D : Layout α ↥U σ} {r : α ↪ β} {c : Slab.Scale ↥U}
    {F : Family D r c Ω J}
    {P : Global n} {x : Ω → {f : SetAt n → ℝ // IsSubmodular f}}
    {u : Node T Ω H} (A : Paid s n m (fun o => (x o).val) u.paid F)

include A in
theorem Paid.launch (B : Type) [Fintype B] (hu : u.positive)
    (hn : s.n = n) (hm : m ≤ n) (ht : t ≤ n) (hP : P.Ready)
    (z : Menu.Signs P.I) (hz : ∀ i ∈ F.ν.support, observe P.target (x i).val u.paid = z)
    (hp : LiveProgress.Reply.Paid (ν := F.ν) (f := fun i => (x i).val)
      (l := u.paid) P.aggregate F.θ)
    (hδ : s.p (-32000321) ≤ c.δ) (hκ : 1 ≤ s.p 1025 * c.κ)
    (G : Ω → Prop) (hg : 0 < prob (u.rows hu).p G)
    (hν : F.ν = Channel.restrict (u.rows hu) G hg)
    (hhalf : 1 / 2 ≤ prob (u.rows hu).p G) (hr : 1 - prob (u.rows hu).p G ≤ s.p (-31360000))
    (Y : Option ↥U → Ω → Bool)
    (hy : ∀ i o, o ∈ F.ν.support → indicator F o i = flag (fun a => Y i a = true) o)
    (arc : Option ↥U → Option ↥U → ℝ → Prop)
    (hedge : LocalAdmissible (u.rows hu) (labelsAt x)
      ((source T Ω H).words (labelsAt x) s n T u) G (factors s) Y arc
      (s.p (-960000)) ((s.n / s.p 320000) / 2))
    (hconn : ∀ i j, ∃ v, Movement.Path arc i j v)
    (hd : ∀ i j, Movement.distance arc i j ≤ c.cost i j) :
    ExteriorTest.{0,0,0,0,0,0,0,0,0,0,0,0} s (testsAt P x B s u hu) F := by
  obtain ⟨V⟩ := A.physical hn hm ht hP z hz
  obtain ⟨v,hv,sv,ev⟩ := hp
  let e : TrialAt P x B s u := Candidate.physical (P.observation.exactProblem IsSubmodular)
    x B s (n^50) u hu V.policy ∅ (max 1 A.q) (le_max_right _ _) (le_max_left _ _)
    A.allowance_cap (A.length hn)
  exact V.test (P := P) (H := F) (s := s) (x := x)
    u.weight ∅ (fun _ _ _ _ => ()) (u.rows hu) G hg Candidate.plan Candidate.charge e
    hν hu.1 (fun i hi => (u.support hu i).mp hi) rfl A.charge
    (fun o ho a ha => (hz o ho).trans (hz a ha).symm) v hv sv ev hn hδ A.M hκ
    A.allowance A.bound A.bias (labelsAt x) Y hy ((source T Ω H).words (labelsAt x) s n T u)
    (factors s) (bounds s) hhalf hr (s.positive _) le_rfl le_rfl arc hedge hconn hd

end
end SFM.PriceTransport.Register
