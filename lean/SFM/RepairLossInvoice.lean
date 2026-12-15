module

public import SFM.RepairLossProxy
public import SFM.EpochCountsTieInvoice
public import SFM.FiniteMenuInvoice

/-!
# A deterministic receipt with reusable local addresses

The global sorted scan uses one family of key prefixes. The reference
scan uses one family at each angular tie, with the old angular prefix
as its incoming set. Repeated addresses require a single paid answer.
-/

@[expose] public section
namespace SFM.BaseField
open Finset Interleave PriceTransport Slots Runs
noncomputable section
open scoped Classical

namespace Invoice

variable {α : Type} {m n d N : ℕ} {S T : Finset (Finset α)}
    {I : Invoice α m d N} {J : Invoice α n d N}

def Backed (I : Invoice α m d N) (S : Finset (Finset α)) :=
  ∀ i, I.a i ∈ S ∧ I.b i ∈ S

theorem Backed.join [DecidableEq α] (hi : I.Backed S) (hj : J.Backed T) :
    (I.join J).Backed (S ∪ T) := by
  intro i
  cases i using Fin.addCases with
  | left j =>
    simpa only [Invoice.join,Fin.append_left] using
      And.intro (mem_union_left T (hi j).1) (mem_union_left T (hi j).2)
  | right j =>
    simpa only [Invoice.join,Fin.append_right] using
      And.intro (mem_union_right S (hj j).1) (mem_union_right S (hj j).2)

theorem Backed.twice [DecidableEq α] (hi : I.Backed S) : (I.join I).Backed S := by
  simpa only [union_self] using hi.join hi

theorem Backed.flip (hi : I.Backed S) : I.flip.Backed S := fun i => (hi i).symm

theorem Backed.paid {k : ℕ} (hi : I.Backed S)
    (proj : Finset α → FiniteMenu.Catalogue.Addr k) {paid : List (FiniteMenu.Catalogue.Addr k)}
    (hp : S.image proj ⊆ paid.toFinset) : I.reads proj ⊆ paid := by
  intro x hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  apply List.mem_toFinset.mp
  apply hp
  apply mem_image_of_mem
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact (hi i).1
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact (hi i).2

end Invoice

namespace Scene

variable {α ι B Z : Type} [DecidableEq α] [Fintype B] [DecidableEq B] [Fintype Z]
    {d N : ℕ} (R : Scene α ι B Z) (P : Finset α)

def localCuts : Finset α → List (List ι) → Finset (Finset α)
  | _, [] => ∅
  | Q, u::r => R.cuts Q u ∪ localCuts (Q ∪ cover R.atom u) r

def proxyCuts (l : List ι) := R.cuts P l ∪ R.localCuts P (R.clumps l)

theorem local_invoice (r : List (List ι)) (hv : Small d N (R.Y ∘ R.label) r.flatten) :
    ∃ I : Invoice α (r.length * R.keys.length) d N,
      (∀ f, I.value f = priceScan R.atom R.label f P R.Y (R.localSort r)) ∧
      I.Backed (R.localCuts P r) := by
  induction r generalizing P with
  | nil =>
    rw [List.length_nil,Nat.zero_mul]
    exact ⟨Invoice.zero _ _ _ _, fun f => Invoice.zero_value f, fun i => Fin.elim0 i⟩
  | cons u r ih =>
    rw [List.flatten_cons] at hv
    obtain ⟨I,hi,hi'⟩ := R.sorted_invoice P u (d := d) (N := N)
      (fun i hi => hv i (List.mem_append_left _ hi))
    obtain ⟨J,hj,hj'⟩ := ih (P ∪ cover R.atom u)
      (fun i hi => hv i (List.mem_append_right _ hi))
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm,localCuts]
    refine ⟨I.join J,fun f => ?_,Invoice.Backed.join hi' hj'⟩
    rw [Invoice.join_value,hi,hj,localSort_cons,priceScan,priceScan,scan_append,
        Path.cover_perm R.atom (R.sorted_perm u)]

theorem proxy_invoice {l : List ι} (ho : R.Ordered l)
    (hv : Small d N (R.Y ∘ R.label) l) :
    ∃ I : Invoice α (2 * (R.keys.length + R.positions l * R.keys.length)) d N,
      (∀ f, I.value f = R.proxy f P l) ∧ I.Backed (R.proxyCuts P l) := by
  obtain ⟨he,hn,_⟩ := clumps_spec ho
  obtain ⟨I,hi,hi'⟩ := R.sorted_invoice P l hv
  have hj := R.local_invoice P (R.clumps l) (d := d) (N := N) (by rwa [he])
  rw [hn] at hj
  obtain ⟨J,hj,hj'⟩ := hj
  rw [two_mul]
  refine ⟨(I.join J.flip).join (I.join J.flip),fun f => ?_,
    (Invoice.Backed.join hi' hj'.flip).twice⟩
  rw [Invoice.join_value,Invoice.join_value,Invoice.flip_value,hi,hj,proxy,two_mul,sub_eq_add_neg]
  rfl

end Scene
end
end SFM.BaseField
