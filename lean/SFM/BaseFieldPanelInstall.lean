module

public import SFM.BaseFieldPanel
public import SFM.BaseFieldFactory
import Mathlib.Tactic.Positivity

/-!
# Installing a reusable terminal panel

The constructed array contains one public instruction per pair
of runs, with its true earlier set. All permutations of each run
and all stable interleavings reuse its calibrated records.
-/

@[expose] public section
noncomputable section
namespace SFM.BaseField.Panel
open Finset Interleave PriceTransport Slots

variable {α ι B Z : Type} [DecidableEq α] [Fintype B] [DecidableEq B]
    [Fintype Z] {n m : ℕ} {ρ : Scene α ι B Z} {P : Finset α}
    {L : Fin n → List ι} {R : Fin m → List ι}

/-- The pair at the stated prefix is a real segment. -/
theorem corner_segment (h : ρ.Segment P (rows L ++ rows R)) (i : Fin n) (j : Fin m) :
    ρ.Segment (corner ρ.atom P L R i j) (L i ++ R j) := by
  have h₁ := swap_perm (earlier L i) (R j ++ later R j) (L i ++ later L i) (earlier R j)
  have h₂ := swap_perm (earlier L i ++ earlier R j ++ L i) (later R j) (later L i) (R j)
  rw [rows_split L i,rows_split R j] at h
  have hm : ρ.Segment P
      (earlier L i ++ earlier R j ++ (L i ++ R j) ++ (later L i ++ later R j)) := by
    simp only [List.append_assoc] at h₁ h₂ h ⊢
    exact (h.perm h₁).perm h₂
  have ht := hm.middle
  rwa [cover_append,← union_assoc] at ht

/-- Nonempty runs of one fine count. -/
def Constant (ρ : Scene α ι B Z) (l : List ι) : Prop :=
  l ≠ [] ∧ ∀ x ∈ l, ∀ y ∈ l,
    tally ρ.N ρ.b ρ.u ρ.q ρ.z (ρ.label x) = tally ρ.N ρ.b ρ.u ρ.q ρ.z (ρ.label y)

def amount (ρ : Scene α ι B Z) (P : Finset α) (L : Fin n → List ι) (R : Fin m → List ι)
    (f : Finset α → ℝ) :=
  8 * (ρ.K:ℝ) * (pairFactor Z ρ.C *
    (ρ.residual f P (rows L ++ rows R) +
      30 * mult Z * ρ.h * mass f P (cover ρ.atom (rows L)) (cover ρ.atom (rows R))))

variable [Nonempty Z]

theorem install_one (h : ρ.Segment P (rows L ++ rows R))
    (i : Fin n) (j : Fin m) (hl : Constant ρ (L i)) (hr : Constant ρ (R j)) :
    ∃ I : Instruction α ι,
      I.pre = corner ρ.atom P L R i j ∧ I.old = L i ++ R j ∧ I.newOrder = L i ++ R j ∧
      (∀ x ∈ L i, ∀ y ∈ R j, I.tile x ≠ I.tile y) ∧ ρ.Ready [I] ∧
      ∀ f, IsSubmodular f → I.target ρ.atom f ≤ amount ρ P L R f := by
  classical
  have hs := corner_segment h i j
  have hnu : L i ++ R j ≠ [] := by simp [hl.1]
  have hd : (L i).Disjoint (R j) :=
    fun {x} hx hy ↦ (List.nodup_append.mp hs.nodup).2.2 x hx x hy rfl
  obtain ⟨X,hX,hX',_,⟨T⟩⟩ := RunTiles.exists_tiles ρ.label
    (signature ρ.N ρ.b ρ.u ρ.q ρ.z) hd hnu
  obtain ⟨I,hpre,hsrc,htar,hready,_,heq,hbill⟩ := Scene.install hs hnu T
    (v := L i ++ R j) (fun _ ↦ rfl)
  refine ⟨I,hpre,hsrc,htar,?_,hready,?_⟩
  · intro x hx y hy he
    exact T.right y hy ((heq x y).mp he ▸ T.left x hx)
  intro f hf
  unfold amount
  apply (hbill f).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hl.1
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ hr.1
  have hp := T.padded_metric ρ.metric ρ.effective.le
  have hn := h.nodup
  rw [rows_split L i,rows_split R j] at hn
  have hcost (k l : X) (_ : k ≠ l) :
      T.padded ρ.D (ρ.C*ρ.u) k l ≤ ρ.D (T.rep k) (T.rep l) + 2 * ρ.C * ρ.u := by
    rw [mul_assoc]
    exact T.padded_le ρ.metric ρ.effective.le k l
  have ht := T.crossing_diameter ρ.atom ρ.tracks ρ.pitch ρ.span hf P ρ.disjoint ρ.one
    ρ.separates hp.nonneg hp.self hcost (earlier L i) (later L i) (earlier R j) (later R j)
    hn (i := ρ.label x) (j := ρ.label y)
    (fun z hz ↦ hl.2 z hz x hx) (fun z hz ↦ hr.2 z hz y hy) ρ.F ρ.G
  dsimp only at ht
  rw [← rows_split L i,← rows_split R j] at ht
  exact ht

theorem install (h : ρ.Segment P (rows L ++ rows R))
    (hl : ∀ i, Constant ρ (L i)) (hr : ∀ j, Constant ρ (R j)) :
    ∃ I : Fin n → Fin m → Instruction α ι,
      Panel ρ.atom P L R I ∧ ρ.Ready (entries I) ∧
      (entries I).length = n*m ∧
      (∀ i j, (I i j).newOrder = L i ++ R j) ∧
      ∀ f, IsSubmodular f → bill ρ.atom f (entries I) ≤ (n:ℝ)*m*amount ρ P L R f := by
  choose I hpre hsrc htar hsep hready hbill using fun i j ↦ install_one h i j (hl i) (hr j)
  refine ⟨I,⟨hpre,hsrc,hsep⟩,?_,entries_length I,htar,?_⟩
  · constructor
    · intro U hU
      obtain ⟨i,j,rfl⟩ := mem_entries.mp hU
      exact (hready i j).1 _ List.mem_cons_self
    · intro U hU
      obtain ⟨i,j,rfl⟩ := mem_entries.mp hU
      exact (hready i j).2 _ List.mem_cons_self
  · intro f hf
    rw [bill,entries_sum]
    apply le_trans (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ hbill i j f hf)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc,le_refl]

end SFM.BaseField.Panel
end

