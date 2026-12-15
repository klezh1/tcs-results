module

public import SFM.PriceTransportInstall

/-!
# Reusing the absolute price records through count translations

Only the order of the keys matters. A public change in mesh origin
can rename every occupied count, even at an unchanged local bin. The
new addressing map takes the old record for that group. It preserves
the finite code, its support, the physical four-corner calls and the
benchmark used for the accuracy test.
-/

@[expose] public section
namespace SFM.Repair

open Finset MeasuredSample MeasuredSample.Mesh CountSort
open scoped Classical
noncomputable section

variable {α ι β δ : Type} [DecidableEq α] [DecidableEq ι] [LinearOrder β]

structure SameBin (p q : Bin α ι β δ) : Prop where
  locate : p.locate = q.locate
  source : ∀ i j, p.source i < p.source j ↔ q.source i < q.source j
  target : p.target = q.target
  rep : p.rep = q.rep
  keys : ∀ i j, p.key i < p.key j ↔ q.key i < q.key j

namespace SameBin

variable [Fintype α] [Fintype ι] {p q : Bin α ι β δ} (hc : SameBin p q)

include hc

omit [Fintype α] [Fintype ι] in
theorem key_eq (i j : ι) : p.key i = p.key j ↔ q.key i = q.key j := by
  have := hc.keys i j
  have := hc.keys j i
  omega

omit [Fintype α] in
theorem ordering :
    Bucket.ordered p.source univ = Bucket.ordered q.source univ := by
  have hr := (Bucket.ordered_pairwise q.source univ).imp
    (fun {i j} h => (hc.source i j).mpr h)
  exact (order_perm p.source q.source).eq_of_pairwise
    (fun _ _ _ _ h h' => (h.not_ge h'.le).elim)
    (Bucket.ordered_pairwise p.source univ) hr

omit [Fintype α] in
theorem sectors (i : ι) (S : Finset ι) :
    slice p.key (p.key i) S = slice q.key (q.key i) S := by
  ext j
  simp only [slice, mem_union, mem_inter, mem_top]
  have := hc.keys i j
  have := hc.keys j i
  by_cases h : j ∈ S <;> simp only [h, true_and, false_and, false_or] <;> omega

omit [Fintype α] in
theorem panel (i : ι) : p.panel (p.key i) = q.panel (q.key i) := by
  funext S
  rw [Bin.panel, Bin.panel, hc.sectors, hc.locate]

omit [Fintype α] in
theorem route (i : ι) : p.route (p.key i) = q.route (q.key i) := by
  funext S
  rw [Bin.route, Bin.route, hc.panel, hc.rep]

omit [Fintype α] in
theorem corners (i : ι) : p.correctionReads (p.key i) = q.correctionReads (q.key i) := by
  rw [Bin.correctionReads, Bin.correctionReads, hc.panel, reads, reads, hc.rep, hc.ordering]

theorem bench [LinearOrder δ] (i : ι) (f : Table α) :
    p.benchmark (p.key i) f = q.benchmark (q.key i) f := by
  rw [Bin.benchmark, Bin.benchmark, ← p.route_table, ← q.route_table, hc.route, hc.target]

theorem value (i : ι) (f : Table α) (a : Record (Option ι)) :
    p.stored (p.key i) a f = q.stored (q.key i) a f := by
  rw [Bin.stored, Bin.stored, hc.route]

def carry (p q : Bin α ι β δ) (a : Bin.Records ι) (d : ℕ) : Record (Option ι) :=
  if hd : ∃ i, q.key i = d then a (p.key hd.choose) else Bin.emptyRecord ι

omit [Fintype α] in
theorem transfer (a : Bin.Records ι) (i : ι) :
    carry p q a (q.key i) = a (p.key i) := by
  rw [carry]
  split
  next he => exact congrArg a ((hc.key_eq _ _).mpr he.choose_spec)
  next he => exact (he ⟨i,rfl⟩).elim

variable {a : Bin.Records ι} {L R k : ℕ} {h : History α} {f : Table α}

theorem prepared (i : ι) (ha : p.Prepared (p.key i) h (a (p.key i))) :
    q.Prepared (q.key i) h (carry p q a (q.key i)) := by
  rw [hc.transfer]
  exact ⟨by rw [← hc.route]; exact ha.record, by rw [← hc.corners]; exact ha.reads⟩

theorem stocked (ha : p.Stocked L R k h a) : q.Stocked L R k h (carry p q a) := by
  constructor
  · intro d hd
    obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    have hu := ha.1 (p.key i) (mem_image_of_mem _ (mem_univ i))
    exact ⟨hc.prepared i hu.1, by rw [hc.transfer]; exact hu.2⟩
  · intro d hd
    rw [carry]
    split
    next he => exact (hd (mem_image.mpr ⟨_,mem_univ _,he.choose_spec⟩)).elim
    · rfl

theorem correct [LinearOrder δ] (ha : p.Correct f a L) : q.Correct f (carry p q a) L := by
  intro d hd
  obtain ⟨i,_,rfl⟩ := mem_image.mp hd
  rw [hc.transfer, ← hc.bench, ← hc.value]
  exact ha _ (mem_image_of_mem _ (mem_univ i))

end SameBin
end
end SFM.Repair
