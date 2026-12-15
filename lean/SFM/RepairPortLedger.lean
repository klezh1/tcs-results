module

public import SFM.RepairPort

/-!
# Comparison ledgers in a larger ambient layout

The prefix of every scan is the image of a local prefix. A ledger for
a dominating local metric is still valid when restricted to the
actual ambient metric on the same atoms.
-/

@[expose] public section
namespace SFM.Repair.Port

open Finset BaseField Interleave PriceTransport
open scoped Classical
noncomputable section

variable {B α ι : Type} (L : Port B α ι) [DecidableEq α] [DecidableEq B]
  {a : List (Instruction B B)} {P : Finset B} {u v : List B}

theorem scan_map (F : Finset α → ι → ℝ) (P : Finset B) (u : List B) :
    scan L.atom F (L.side P) (u.map L.e) =
      scan atOne (fun U i => F (L.side U) (L.e i)) P u := by
  induction u generalizing P with
  | nil => rfl
  | cons i u ih =>
    simp only [List.map_cons,scan,atOne]
    simpa only [side_union,block_one] using
      congrArg (fun t => F (L.side P) (L.e i) + t) (ih (P ∪ {i}))

theorem diff (F : Finset α → ι → ℝ) (I : Instruction B B) :
    (L.push I).diff L.atom F = I.diff atOne (fun U i => F (L.side U) (L.e i)) := by
  exact congrArg₂ (· - ·) (L.scan_map F I.pre I.newOrder) (L.scan_map F I.pre I.old)

theorem ledger (h : Ledger atOne P u v a) :
    Ledger L.atom (L.side P) (u.map L.e) (v.map L.e) (a.map L.push) := by
  refine ⟨h.perm.map L.e,?_,?_,?_⟩
  · intro J hJ
    obtain ⟨I,hi,rfl⟩ := List.mem_map.mp hJ
    obtain ⟨l,hl⟩ := h.prefixSet I hi
    exact ⟨l.map L.e,(congrArg L.side hl).trans (L.side_cover _ _)⟩
  · intro F
    rw [L.scan_map,L.scan_map,List.map_map,← h.difference]
    simp only [Function.comp_def,L.diff]
  · intro J hJ i hii
    obtain ⟨I,hi,rfl⟩ := List.mem_map.mp hJ
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (show i ∈ I.old.map L.e from hii)
    exact List.mem_map_of_mem (h.interior I hi hj)

variable (hd : ∀ i j, i ≠ j → Disjoint (L.atom i) (L.atom j))
  (ha : ∀ i, Disjoint L.pre (L.atom (L.e i)))
include hd ha

omit [DecidableEq B] in
theorem apart {U V : Finset B} (h : Disjoint U V) :
    Disjoint (L.side U) (L.block V) := by
  refine disjoint_left.mpr ?_
  intro x hx hy
  obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp hy
  rcases mem_union.mp hx with hp|hb
  · exact disjoint_left.mp (ha j) hp hxj
  obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp hb
  exact disjoint_left.mp (hd (L.e i) (L.e j)
    (fun he => disjoint_left.mp h hi (L.e.injective he ▸ hj))) hxi hxj

variable {D : B → B → ℝ} {D' : ι → ι → ℝ} {d : ℝ} {K : ℕ}
  (hle : ∀ i j, D' (L.e i) (L.e j) ≤ D i j)
include hle

theorem valid {I : Instruction B B} (hi : I.Valid atOne D d) :
    (L.push I).Valid L.atom D' d := by
  refine ⟨hi.1.map L.e.injective,?_,?_⟩
  · change Disjoint (L.side I.pre) (cover L.atom (I.old.map L.e))
    rw [← L.block_cover]
    exact L.apart hd ha hi.2.1
  · intro t ht
    obtain ⟨hf,hf'⟩ := hi.2.2 t ht
    refine ⟨?_,hf'⟩
    intro n hn i hI j hJ hm
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (show i ∈ I.old.map L.e from hI)
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (show j ∈ I.old.map L.e from hJ)
    apply (hle i j).trans
    apply hf n hn i hi j hj
    intro k hk
    rw [← L.pilot_mask I t k i,← L.pilot_mask I t k j]
    exact hm k hk

theorem usable (h : Usable atOne D d K a) :
    Usable L.atom D' d K (a.map L.push) := by
  intro J hJ
  obtain ⟨I,hi,rfl⟩ := List.mem_map.mp hJ
  exact ⟨L.valid hd ha hle (h I hi).1,(h I hi).2⟩

omit hle in
theorem ready {Y Y' Z Z' : Type} [Fintype Y] [DecidableEq Y] [Fintype Z]
    [Fintype Y'] [DecidableEq Y'] [Fintype Z']
    {R : Scene B B Y Z} {S : Scene α ι Y' Z'}
    (hsa : R.atom = atOne) (hta : S.atom = L.atom)
    (he : ∀ i j, S.cost (L.e i) (L.e j) ≤ R.cost i j)
    (hδ : S.d = R.d) (hk : S.K = R.K) (hn : S.n = R.n) (h : R.Ready a) :
    S.Ready (a.map L.push) := by
  rcases h with ⟨hu,hc⟩
  rw [hsa] at hu
  rw [Scene.Ready,hta,hδ,hk,hn]
  refine ⟨L.usable hd ha he hu,?_⟩
  intro J hJ
  obtain ⟨I,hi,rfl⟩ := List.mem_map.mp hJ
  exact hc I hi

end
end SFM.Repair.Port
