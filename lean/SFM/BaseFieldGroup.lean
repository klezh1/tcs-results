module

public import SFM.BaseFieldFactory
public import SFM.BaseFieldPanel
public import SFM.BaseFieldLoss
import Mathlib.Tactic.Positivity

/-!
# Collection within a single uniform run

The installer uses one occupied tile for each signed signature.
Any new list with the same subsequence on every signature uses
the same measured comparison. The ordering priority is constant,
so this comparison leaves the weighted residual unchanged.
-/

@[expose] public section
noncomputable section
namespace SFM.PriceTransport.Path

variable {ι X Y : Type*} [DecidableEq X] [DecidableEq Y]
  {u v : List ι} {p : ι → X} {r : ι → Y}

/-- A public relabeling of the occupied fibers. -/
theorem Within.relabel (hw : Within p u v)
    (he : ∀ i ∈ u, ∀ j ∈ u, p i = p j ↔ r i = r j) : Within r u v := by
  intro t
  by_cases ht : ∃ i ∈ u, r i = t
  · obtain ⟨i,hi,rfl⟩ := ht
    have hf (l : List ι) (hl : l ⊆ u) :
        l.filter (fun j ↦ r j == r i) = l.filter (fun j ↦ p j == p i) := by
      refine List.filter_congr ?_
      intro j hj
      exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq,he j (hl hj) i hi])
    rw [hf u (List.Subset.refl _),hf v (fun _ h ↦ hw.perm.mem_iff.mpr h),hw]
  · have hf (l : List ι) (hl : l ⊆ u) : l.filter (fun i ↦ r i == t) = [] :=
      List.filter_eq_nil_iff.mpr fun i hi hh ↦ ht ⟨i,hl hi,beq_iff_eq.mp hh⟩
    rw [hf u (List.Subset.refl _),hf v (fun _ h ↦ hw.perm.mem_iff.mpr h)]

end SFM.PriceTransport.Path

namespace SFM.BaseField
open Finset Interleave PriceTransport SFM.PriceTransport.Path Slots
open scoped Classical

variable {α ι B Z : Type} [DecidableEq α] [Fintype B] [DecidableEq B] [Fintype Z]
    {ρ : Scene α ι B Z} {P : Finset α} {l v : List ι}

namespace Scene

def tileKey (ρ : Scene α ι B Z) := signature ρ.N ρ.b ρ.u ρ.q ρ.z ∘ ρ.label

def Uniform (ρ : Scene α ι B Z) (l : List ι) : Prop :=
  l ≠ [] ∧ ∀ i ∈ l, ∀ j ∈ l, ρ.key i = ρ.key j

def collectionFactor (ρ : Scene α ι B Z) := 8 * (ρ.K : ℝ) * pairFactor Z ρ.C

theorem collectionFactor_nn (ρ : Scene α ι B Z) : 0 ≤ ρ.collectionFactor :=
  mul_nonneg (by positivity) (factor_nonneg ρ.one)

theorem Uniform.count (h : ρ.Uniform l) (i : ι) (hi : i ∈ l) (j : ι) (hj : j ∈ l) :
    tally ρ.N ρ.b ρ.u ρ.q ρ.z (ρ.label i) = tally ρ.N ρ.b ρ.u ρ.q ρ.z (ρ.label j) :=
  (key_eq.mp (h.2 i hi j hj)).2

theorem Uniform.priority (h : ρ.Uniform l) (i : ι) (hi : i ∈ l) (j : ι) (hj : j ∈ l) :
    ρ.Y (ρ.label i) = ρ.Y (ρ.label j) :=
  (key_eq.mp (h.2 i hi j hj)).priority_eq _

theorem Uniform.residual (h : ρ.Uniform l) (hp : l.Perm v)
    (f : Finset α → ℝ) (P : Finset α) :
    ρ.residual f P l = ρ.residual f P v := by
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ h.1
  have hs (w : List ι) (hw : w.Perm l) :
      priceScan ρ.atom ρ.label f P ρ.Y w =
        (f (P ∪ cover ρ.atom l) - f P) * ρ.Y (ρ.label i) := by
    have hu := scan_price_one ρ.atom f (z := fun _ ↦ 1) P (u := w) (by simp)
    rw [Path.cover_perm ρ.atom hw] at hu
    rw [← hu, ← Pressure.scan_mul,priceScan]
    refine scan_congr ρ.atom P ?_
    intro Q j hj
    simp only [price,Function.comp_apply,h.priority j (hw.mem_iff.mp hj) i hi,mul_one]
  rw [Scene.residual,Scene.residual,← sub_eq_zero,scanWeighted_change ρ.atom ρ.label f P
    (fun _ ↦ hp.mem_iff)]
  exact sub_eq_zero.mpr ((hs v hp.symm).trans (hs l (.refl _)).symm)

theorem install_collection (h : ρ.Segment P l) (hu : ρ.Uniform l) :
    ∃ I : Instruction α ι, I.pre = P ∧ I.old = l ∧ I.newOrder = l ∧ ρ.Ready [I] ∧
      (∀ v, Within ρ.tileKey l v → Within I.tile l v) ∧
      ∀ f, IsSubmodular f → I.target ρ.atom f ≤ ρ.collectionFactor * ρ.residual f P l := by
  have hs : ρ.Segment P (l ++ []) := by simpa using h
  have hn : l ++ [] ≠ [] := by simpa using hu.1
  obtain ⟨X,hX,hX',_,⟨T⟩⟩ := RunTiles.exists_tiles ρ.label
    (signature ρ.N ρ.b ρ.u ρ.q ρ.z) (L := l) (R := []) (by simp) hn
  obtain ⟨I,hpre,hsrc,htar,hready,hw,_,hbill⟩ := install hs hn T (v := l ++ []) (fun _ ↦ rfl)
  refine ⟨I,hpre,hsrc.trans (List.append_nil _),htar.trans (List.append_nil _),
    hready,?_,?_⟩
  · intro w hp
    apply hw
    apply hp.relabel
    intro i hi j hj
    have hi' := T.agree i (List.mem_append_left _ hi)
    have hj' := T.agree j (List.mem_append_left _ hj)
    change signature _ _ _ _ _ (ρ.label i) = signature _ _ _ _ _ (ρ.label j) ↔ _
    rw [← hi',← hj']
    constructor
    · intro he
      apply T.unique
      simp only [bit,T.left i hi,T.left j hj,decide_true,he]
    · exact fun he ↦ by rw [he]
  · intro f hf
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hu.1
    have hm := T.padded_metric ρ.metric ρ.effective.le
    have hcost (i j : X) (_ : i ≠ j) :
        T.padded ρ.D (ρ.C*ρ.u) i j ≤ ρ.D (T.rep i) (T.rep j) + 2 * ρ.C * ρ.u := by
      rw [mul_assoc]
      exact T.padded_le ρ.metric ρ.effective.le i j
    have ht := T.collection_diameter ρ.atom ρ.tracks (ρ.tracks.positive.le.trans ρ.pitch)
      hf P ρ.disjoint h.nodup (i := ρ.label x) (fun y hy ↦ hu.count y hy x hx)
      ρ.F ρ.G ρ.one ρ.separates hm.nonneg hm.self hcost
    have hb := hbill f
    rw [List.append_nil] at hb
    rw [collectionFactor,mul_assoc]
    exact hb.trans (mul_le_mul_of_nonneg_left ht (by positivity))

end Scene
variable [Fintype ι] [DecidableEq ι]

theorem Ledger.score_bound {a : List (Instruction α ι)} (h : Ledger ρ.atom P l v a)
    (hr : ρ.Ready a) (t : Instruction α ι → ℝ) (ht : ∀ I ∈ a, I.phase (t I))
    {f : Finset α → ℝ} (hf : IsSubmodular f) :
    |ρ.score f P v - ρ.score f P l| ≤ 16 * measuredBill ρ.atom f t a := by
  let F := price ρ.atom f (ρ.q ∘ ρ.label)
  have hd (I : Instruction α ι) (hI : I ∈ a) :
      |I.diff ρ.atom F| ≤ 16 * I.cost ρ.atom f (t I) := by
    by_cases hn : I.old = []
    · have hm := List.Perm.nil_eq (hn ▸ I.perm : ([] : List ι).Perm I.newOrder)
      rw [Instruction.diff,hn,hm,sub_self,abs_zero]
      exact mul_nonneg (by norm_num) (I.nonnegative ρ.atom f ρ.disjoint hf _)
    obtain ⟨x,_⟩ := List.exists_mem_of_ne_nil _ hn
    have hv := (hr.1 I hI).1
    have hx := (I.pilot (t I)).scan_loss ρ.atom I.pre ρ.label (ρ.label x) hf ρ.disjoint
      hv.1 I.tile (I.separates (ht I hI)) I.stable (hv.2.2 _ (ht I hI)).1
      (K := 16) (by norm_num) ρ.q ρ.lip
    rw [Instruction.diff,abs_sub_comm]
    exact hx
  change |scan ρ.atom F P v - scan ρ.atom F P l| ≤ _
  rw [← h.difference F]
  clear h ht hr
  induction a with
  | nil => simp [measuredBill]
  | cons I a ih =>
    have hx := ih (fun J hJ ↦ hd J (List.mem_cons_of_mem _ hJ))
    have hi := hd I List.mem_cons_self
    simp only [measuredBill,List.map_cons,List.sum_cons,mul_add] at hx ⊢
    exact (abs_add_le _ _).trans (add_le_add hi hx)

end SFM.BaseField
end

