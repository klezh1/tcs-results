module

public import SFM.InternalPriceInstallFamily
public import SFM.BaseFieldShare

/-!
# Reusing the installed comparison after changing its endpoints

The public word is decoded once using the full signed history. Every
instruction with a booked anchor then has a legal phase and all four
corners of every actual pass paid. The accuracy statement is restricted
to inputs on which no installed pilot rings its alarm.
-/

@[expose] public section
namespace SFM.InternalPrice.Install
open Finset FiniteMenu FiniteMenu.Catalogue BaseField LiveProgress
open scoped Classical
noncomputable section

variable {s : Budget.Scale} {n : ℕ} {α ι W : Type} [Fintype W]
  {G : Global n}

def anchors (a : W → List (Instruction α ι)) (w : W) := (a w).map Instruction.anchor

def Family.anchored {a : W → List (Instruction α ι)} (H : Family s n a) :
    Family s n (anchors a) where
  positions := H.positions
  depth := H.depth
  keys := H.keys
  empty w h := by simp [anchors,H.empty w h]
  total := H.total
  levels := H.levels
  width := H.width
  length w := by simpa only [anchors,List.length_map] using H.length w
  passes w I hI := by
    obtain ⟨J,hJ,rfl⟩ := List.mem_map.mp hI
    exact H.passes w J hJ
  ground w I hI := by
    obtain ⟨J,hJ,rfl⟩ := List.mem_map.mp hI
    exact H.ground w J hJ
  capped w I hI := by
    obtain ⟨J,hJ,rfl⟩ := List.mem_map.mp hI
    exact H.capped w J hJ

variable [DecidableEq α] (A : ι → Finset α) (proj : Finset α → Addr n)
  {l : List (Addr n)} {Ω : Type} {ν : SlabSlack.Law Ω} {f : Ω → Addr n → ℝ}
  {a : List (Instruction α ι)}

structure Lookup (a : List (Instruction α ι)) (l : List (Addr n)) where
  phase : Instruction α ι → ℝ
  legal : ∀ I : Instruction α ι, I.anchor ∈ a → I.phase (phase I)
  paid : ∀ I : Instruction α ι, I.anchor ∈ a → I.physical A proj (phase I) ⊆ l

theorem lookup (v : Schedule.Fits a G) (i : Fin G.letters) (hp : v.reads A proj i ⊆ l)
    (r : Reply ν f G.target l) :
    ∃ t : Lookup A proj a l, ∀ o ∈ ν.support, ∀ b : ℝ,
      let u := fun U => f o (proj U) - b
      ¬ Schedule.alarm a A (v.draw.decode i) u →
      ∀ I : Instruction α ι, I.anchor ∈ a → I.cost A u (t.phase I) ≤ I.target A u := by
  obtain ⟨t,ht,he⟩ := Schedule.select a A proj v.sized v.heights
    (fun _ hI => (Schedule.passes a hI n).trans v.charge) _ hp
  let c := stored (t r.signs)
  have hl (o : Ω) (ho : o ∈ ν.support) (b : ℝ) (I : Instruction α ι) (hI : I.anchor ∈ a) :
      c I = Schedule.time a A (v.draw.decode i) (fun U => f o (proj U) - b) I.anchor := by
    unfold c stored
    rw [r.same o ho]
    exact he (f o) b _ hI
  have hs (I : Instruction α ι) (hI : I.anchor ∈ a) : I.phase (c I) := by
    have hsupp : ν.support.Nonempty := by
      by_contra hn
      have he := ν.mass
      rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at he
      exact zero_ne_one he
    obtain ⟨o,ho⟩ := hsupp
    rw [hl o ho 0 I hI, ← I.anchor_phase]
    exact Schedule.legal a A (v.draw.decode_mem i) _ _ hI
  have hv (I : Instruction α ι) (hI : I.anchor ∈ a) : I.physical A proj (c I) ⊆ l := by
    have h := ht r.signs I.anchor hI
    rw [Instruction.physical, Instruction.anchor_reads] at h
    exact h
  refine ⟨⟨c,hs,hv⟩,?_⟩
  intro o ho b u h I hI
  change I.cost A u (c I) ≤ I.target A u
  rw [hl o ho b I hI, ← I.anchor_cost, ← I.anchor_target]
  exact le_of_not_gt fun hbad => h ⟨⟨I.anchor,List.mem_toFinset.mpr hI⟩,hbad⟩

end
end SFM.InternalPrice.Install
