module

public import SFM.FilterSliceIssue

/-!
# Pricing the actual movement records in an epoch

The chosen pair at each recorded macro boundary has the quoted
conditional price. Freshness is pathwise, proved by replaying all
earlier proposals on the current branch.
-/

@[expose] public section
namespace SFM.Prior.Control.Program.Slice
open Finset Budget RestrictionAudit InformationCost Information Movement Resample
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} {H : Ground n → Type}
    {I J B : Type} [Fintype ι] [Fintype I] [Fintype B]
    {M : Kernels.Menu (SetAt n) I J}
    {F : Program T ι B H M} {π : Input n ι} {e : Tag T}
    {s : Scale} {A : Review T ι H} {D : FilterAccess ι H}
    {forecast : Node T ι H → ι → Prop}
    (S : F.Slice π e) (V : F.Valid A s π) (C : F.Filtered A s π D forecast)

def Separated (S : F.Slice π e) (s : Scale) :=
  S.ground.Separated (RestrictionAudit.distance (S.node.rows S.ready.positive) (target π))
    (s.p (-32000032))

def moves (S : F.Slice π e) (V : F.Valid A s π) (C : F.Filtered A s π D forecast)
    (hs : S.Separated s) : FilterSweep.Moves S.timeline T s where
  core i := i ∈ Set.range S.ground.origin
  separated i j hi hj hn := by
    obtain ⟨k, rfl⟩ := hi
    obtain ⟨l, rfl⟩ := hj
    erw [S.ready.ordinary]
    exact (s.positive _).trans_le (hs k l (fun h => hn (congrArg _ h)))
  dummy := (.inl false,.inl true)
  different := by simp
  move := F.issued π e
  known := (F.run π).read_known (P M) π (blank T ι H) T none _
  valid t ht x hx q h := by
    obtain ⟨z⟩ := S.issue V C hx ht h
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩,hd,_⟩ := z.emits.charged
    exact ⟨⟨z.E.live.origin i,hi⟩,⟨z.E.live.origin j,hj⟩,hd⟩
  cheap _ ht _ hx _ h := S.price V C hx ht h
  fresh t u htu hu x hx q r hq hr := by
    obtain ⟨z⟩ := S.issue V C hx hu hr
    have he : tagAt z.r = e := by rw [tagAt,z.stage]; exact S.tag V
    have hf := (S.scan V C hx z.v he z.stage).fresh t htu q hq
    exact fun h => hf (h.symm ▸ z.emits.charged.1)
  enforce t ht x hx q h hk := by
    obtain ⟨z⟩ := S.issue V C hx ht h
    have he : tagAt z.u = e := by rw [tagAt,z.next]; exact S.tag V
    exact z.agrees _ ((S.kept V z.w he z.next).mp hk)
  refresh _ ht _ hx _ h := S.next_sweep V C hx ht h

end
end SFM.Prior.Control.Program.Slice
