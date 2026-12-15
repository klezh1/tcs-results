module

public import SFM.RestrictionAuditBundle

/-!
# The correctness tests and charges of setup form finite families

Only validation of the stored scalar codes enters the conditional
error predicate. Its atomic tests compare a normalized minor against a
fixed benchmark. The conjunction may include any collection of tests,
regardless of how many times a test is repeated.
-/

@[expose] public section
namespace SFM.RestrictionAudit.Setup
open Finset MeasuredSample MeasuredSample.Mesh PriceTransport FiniteMenu
open scoped Classical
noncomputable section

variable {α I : Type}

def conjunction (A : Finset (Table α → Prop)) : Finset (Table α → Prop) :=
  A.powerset.image fun U f => ∀ p ∈ U, p f

theorem conjunction_mem {A : Finset (Table α → Prop)} (S : I → Prop) (P : I → Table α → Prop)
    (hp : ∀ i, S i → P i ∈ A) :
    (fun f => ∀ i, S i → P i f) ∈ conjunction A := by
  let U := A.filter fun p => ∃ i, S i ∧ p = P i
  refine mem_image.mpr ⟨U,mem_powerset.mpr (filter_subset _ _),?_⟩
  funext f
  apply propext
  constructor
  · exact fun h i hi => h (P i) (mem_filter.mpr ⟨hp i hi,i,hi,rfl⟩)
  · intro h p hu
    obtain ⟨i,hi,rfl⟩ := (mem_filter.mp hu).2
    exact h i hi

theorem all_mem {A : Finset (Table α → Prop)} (P : I → Table α → Prop)
    (hp : ∀ i, P i ∈ A) : (fun f => ∀ i, P i f) ∈ conjunction A := by
  simpa only [true_implies] using conjunction_mem (fun _ => True) P (fun i _ => hp i)

variable {ι β δ : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    [LinearOrder β] [LinearOrder δ] (L R k : ℕ)

def tests (α : Type) [Fintype α] {σ : Type} [Fintype σ] [DecidableEq σ]
    (target : Option σ ↪ δ) :
    Finset (Table α → Prop) :=
  univ.image fun z : (Finset (Option σ) → Finset α) ×
      ↥(Calib.stock (Option σ) L R k) =>
    let table := localTable z.1 (some (z.1 ∅))
    fun f =>
      let b := Bucket.benchmark target (table f)
      let a := saved z.1 (some (z.1 ∅)) z.2.val f
      b ≤ a ∧ a ≤ Bucket.limit L b

theorem bin_correct {p : Bin α ι β δ} {a : Bin.Records ι} {h : History α}
    (ha : p.Stocked L R k h a) :
    (fun f => p.Correct f a L) ∈ conjunction (tests L R k α p.target) := by
  apply conjunction_mem (fun d => d ∈ occupied p.key) (fun d f => p.Accurate L d f (a d))
  intro d hd
  refine mem_image.mpr ⟨(p.route d,⟨a d,(ha.1 d hd).2⟩),mem_univ _,?_⟩
  funext f
  dsimp only
  rw [p.route_table]
  rfl

def bundles (n : ℕ) (α : Type) [Fintype α] (targets : ∀ m, Option (Fin m) ↪ δ) :=
  conjunction ((range (n+1)).biUnion fun m => conjunction (tests L R k α (targets m)))

theorem bundle_correct {m : ℕ → ℕ} {p : ∀ b, Bin α (Fin (m b)) β δ} {S : Finset ℕ}
    {a : Bundle.Records (fun b => Fin (m b))} {h : History α} {n : ℕ}
    (targets : ∀ m, Option (Fin m) ↪ δ) (ht : ∀ b ∈ S, (p b).target = targets (m b))
    (hm : ∀ b ∈ S, m b ≤ n) (ha : Bundle.Stored S p L R k h a) :
    (fun f => Bundle.Correct S p L f a) ∈ bundles L R k n α targets := by
  exact conjunction_mem (fun b => b ∈ S) (fun b f => (p b).Correct f (a b) L)
    (fun b hb => mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le (hm b hb)),
      by rw [← ht b hb]; exact bin_correct L R k (ha.1 b hb)⟩)

end
end SFM.RestrictionAudit.Setup
