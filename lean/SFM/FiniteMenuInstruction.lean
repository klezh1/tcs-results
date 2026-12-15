module

public import SFM.FiniteMenuStockSize
public import SFM.PriceTransportSize

/-!
# The physical affine record of a transport instruction

Each elementary reading uses the four actual corners, even if the
projection identifies some of them. The common normalization cancels.
The same emitted form certifies a cap after changing the order.
-/

@[expose] public section
namespace SFM
open Finset Kernels FiniteMenu FiniteMenu.Catalogue
open scoped Classical
noncomputable section

namespace FiniteMenu.Global
variable {n : ℕ} (G : Global n)

theorem seed_entry (a : Addr n) : entry a ∈ G.seed :=
  mem_union_left _ (mem_union_left _ (mem_union_left _ (entry_mem _ _)))

theorem four {a b c d : Addr n} (hn : 2 ≤ G.bound) :
    minus ((entry a).combine (entry b) 1 1) ((entry c).combine (entry d) 1 1) ∈
      G.measured :=
  expand_mono _ _ hn (minus_mem
    (mem_step (G.seed_entry _) (G.seed_entry _) G.one G.one)
    (mem_step (G.seed_entry _) (G.seed_entry _) G.one G.one) G.one G.neg)

theorem compare {a b : Form (Addr n)} (ha : a ∈ G.sums) (hb : b ∈ G.sums) :
    minus a b ∈ G.target :=
  G.aggregate_in (expand_mono G.sums G.numbers (Nat.succ_pos _ : 1 ≤ G.bound)
    (minus_mem ha hb G.one G.neg))

end FiniteMenu.Global

namespace BaseField.Instruction
open PriceTransport PriceTransport.Pass Interleave

variable {α ι : Type} [DecidableEq α] {n : ℕ} (I : Instruction α ι)
    (A : ι → Finset α) (proj : Finset α → Addr n)
    (t : ℝ) {h : List (Addr n)} {G : Global n}

def maskForm (j : ℕ) : Form (Addr n) :=
  let U := Interleave.cover A (front [I.old] ((I.pilot t).mask j))
  let V := Interleave.cover A (back [I.old] ((I.pilot t).mask j))
  minus ((entry (proj (I.pre ∪ U))).combine (entry (proj (I.pre ∪ V))) 1 1)
    ((entry (proj I.pre)).combine (entry (proj (I.pre ∪ U ∪ V))) 1 1)

theorem mask_eval (j : ℕ) (w : Addr n → ℝ) (off : ℝ) :
    (I.maskForm A proj t j).eval w =
      volume A I.pre [I.old] ((I.pilot t).mask j) (fun a => w (proj a) - off) := by
  simp only [maskForm,eval_minus,Form.eval_combine,eval_entry,Rat.cast_one,volume,Interleave.mass]
  ring

def physical (t : ℝ) := (I.reads A t).map proj

theorem physical_length : (I.physical A proj t).length = 4 * I.passes := by
  rw [physical,List.length_map,I.read_count]

theorem mask_paid (paid : I.physical A proj t ⊆ h)
    (j : ℕ) (hj : j < (I.pilot t).len) : (I.maskForm A proj t j).Supported h := by
  let U := Interleave.cover A (front [I.old] ((I.pilot t).mask j))
  let V := Interleave.cover A (back [I.old] ((I.pilot t).mask j))
  have he {a : Finset α} (ha : a ∈ [I.pre, I.pre ∪ U, I.pre ∪ V, I.pre ∪ U ∪ V]) :
      (entry (proj a)).Supported h :=
    entry_supported (paid (List.mem_map_of_mem (f := proj)
      (List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,ha⟩)))
  exact minus_supported
    (Form.combine_supported (he (by simp [U])) (he (by simp [V])) _ _)
    (Form.combine_supported (he (by simp)) (he (by simp [U,V])) _ _)

omit [DecidableEq α] in
def weight (j : Fin (I.pilot t).len) := (I.rational t j.val j.isLt).choose

omit [DecidableEq α] in
theorem weight_eq (j : Fin (I.pilot t).len) :
    (I.weight t j:ℝ) = (I.pilot t).radius j :=
  (I.rational t j.val j.isLt).choose_spec.symm

omit [DecidableEq α] in
theorem weight_mem (hs : G.Sized) (hc : I.Capped n) (j : Fin (I.pilot t).len) :
    I.weight t j ∈ G.numbers := by
  obtain ⟨a,ha,he⟩ := hs.radius hc t j j.isLt
  have hz : I.weight t j = a := Rat.cast_injective (by rw [I.weight_eq,he] : _ = (_:ℝ))
  exact hz.symm ▸ ha

def entryCost (j : Fin (I.pilot t).len) : Form (Addr n) :=
  let z := I.maskForm A proj t j
  z.combine z (I.weight t j) (I.weight t j)

def capForm := totalForm (I.entryCost A proj t) univ

theorem cap_eval (w : Addr n → ℝ) (off : ℝ) :
    (I.capForm A proj t).eval w = I.cost A (fun a => w (proj a) - off) t := by
  rw [capForm,eval_total,cost,PriceTransport.Pilot.cap,← Fin.sum_univ_eq_sum_range,mul_sum]
  refine sum_congr rfl (fun j _ => ?_)
  rw [entryCost,Form.eval_combine,I.weight_eq,I.mask_eval A proj t _ w off,two_mul]

theorem cap_paid (paid : I.physical A proj t ⊆ h) : (I.capForm A proj t).Supported h :=
  total_supported (f := I.entryCost A proj t) (fun j => Form.combine_supported
    (I.mask_paid A proj t paid j j.isLt) (I.mask_paid A proj t paid j j.isLt) _ _) _

theorem cap_mem (hs : G.Sized) (hc : I.Capped n) (hb : I.passes ≤ G.bound) :
    I.capForm A proj t ∈ G.sums := by
  have h4 : 2 ≤ G.bound := (by decide : 2 ≤ 16).trans hs.R
  have hm (j) : I.maskForm A proj t j ∈ G.measured := G.four h4
  have hp := I.weight_mem t hs hc
  have terms (j : Fin (I.pilot t).len) : I.entryCost A proj t j ∈ step G.measured G.numbers :=
    mem_step (hm j.val) (hm j.val) (hp j) (hp j)
  exact total_le terms univ (by rw [card_univ,Fintype.card_fin,I.length]; exact hb)

end BaseField.Instruction
end
end SFM
