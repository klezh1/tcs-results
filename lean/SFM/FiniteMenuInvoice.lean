module

public import SFM.BaseFieldInvoice
public import SFM.FiniteMenuInstruction

/-!
# Reading the stable-sort invoice and the pilot score

All order-price differences have signed dyadic coefficients.
The projected addresses may coincide. Each normalization constant
cancels before it can affect a subsequent sign test.
-/

@[expose] public section
namespace SFM
open Finset Kernels FiniteMenu FiniteMenu.Catalogue
open scoped Classical
noncomputable section

namespace FiniteMenu.Global
variable {n : ℕ} (G : Global n)

theorem signed_fraction {a : ℤ} {b : ℕ} (ha : |a| ≤ (G.bound : ℤ)) (hb : b ≤ G.bound) :
    (a:ℚ) / (b:ℚ) ∈ G.numbers := by
  rw [abs_le] at ha
  have hc : (a:ℚ) / (b:ℚ) ∈ rationals G.bound := by
    let u : Fin (2*G.bound+1) := ⟨((G.bound:ℤ)+a).toNat,by omega⟩
    let v : Fin (G.bound+1) := ⟨b,Nat.lt_succ_of_le hb⟩
    refine mem_image.mpr ⟨(u,v),mem_univ _,?_⟩
    change (((u.val:ℤ)-G.bound:ℤ):ℚ) / (v.val:ℚ) = _
    rw [show (u.val:ℤ)-G.bound=a by unfold u; dsimp; omega]
  exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ hc)))

theorem sixteen (hs : G.Sized) : 16 ∈ G.numbers := by
  simpa using G.fraction hs.R (show 1 ≤ G.bound from Nat.succ_pos _)

end FiniteMenu.Global

namespace BaseField.Invoice
variable {α : Type} {m d N n : ℕ} (I : Invoice α m d N)
    (φ : Finset α → Addr n) {G : Global n} {l : List (Addr n)}

def coefficient (i : Fin m) : ℚ := (I.weight i:ℚ) / (2:ℚ)^d

def term (i : Fin m) :=
  (entry (φ (I.a i))).combine (entry (φ (I.b i))) (I.coefficient i) (-I.coefficient i)

def form := totalForm (I.term φ) univ

def reads := (List.ofFn I.a ++ List.ofFn I.b).map φ

theorem read_count : (I.reads φ).length = 2*m := by simp [reads,two_mul]

theorem paid (hl : I.reads φ ⊆ l) : (I.form φ).Supported l := by
  apply total_supported (f := I.term φ)
  intro i
  exact Form.combine_supported
    (entry_supported (hl (List.mem_map_of_mem (f := φ)
      (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩)))))
    (entry_supported (hl (List.mem_map_of_mem (f := φ)
      (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i,rfl⟩))))) _ _

theorem form_eval (w : Addr n → ℝ) (off : ℝ) :
    (I.form φ).eval w = I.value (fun S => w (φ S) - off) := by
  rw [form,eval_total,value]
  refine sum_congr rfl fun i _ => ?_
  rw [term,Form.eval_combine,eval_entry,eval_entry,coefficient]
  push_cast
  ring

theorem mem (hm : m ≤ G.bound) (hd : 2^d ≤ G.bound) (hn : N ≤ G.bound) :
    I.form φ ∈ G.sums := by
  apply total_le (f := I.term φ) _ _ (by rw [card_univ,Fintype.card_fin]; exact hm)
  intro i
  have hw := (I.bounded i).trans (Int.ofNat_le.mpr hn)
  have hw' : |-I.weight i| ≤ (G.bound:ℤ) := by rw [abs_neg]; exact hw
  exact mem_step (G.entry_in _) (G.entry_in _)
    (by simpa [coefficient] using G.signed_fraction hw hd)
    (by simpa [coefficient,neg_div] using G.signed_fraction hw' hd)

def book (collection mass : Form (Addr n)) (factor : ℚ) :=
  (I.form φ).combine (collection.combine mass 16 factor) 1 1

variable {collection mass : Form (Addr n)} {factor : ℚ}

theorem book_paid (hl : I.reads φ ⊆ l) (hc : collection.Supported l)
    (hM : mass.Supported l) : (I.book φ collection mass factor).Supported l :=
  Form.combine_supported (I.paid φ hl) (Form.combine_supported hc hM _ _) _ _

theorem book_mem (hs : G.Sized) (hm : m ≤ G.bound) (hd : 2^d ≤ G.bound)
    (hn : N ≤ G.bound) (hc : collection ∈ G.sums) (hM : mass ∈ G.sums)
    (ha : factor ∈ G.numbers) : I.book φ collection mass factor ∈ G.aggregate :=
  expand_mono G.sums G.numbers ((by decide : 2 ≤ 16).trans hs.R)
    (mem_step (step_subset _ _ (I.mem φ hm hd hn))
      (mem_step hc hM (G.sixteen hs) ha) G.one G.one)

theorem book_eval (w : Addr n → ℝ) (off : ℝ) :
    (I.book φ collection mass factor).eval w =
      I.value (fun S => w (φ S) - off) + 16 * collection.eval w + (factor:ℝ) * mass.eval w := by
  rw [book,Form.eval_combine,Form.eval_combine,I.form_eval φ w off]
  push_cast
  ring

end BaseField.Invoice
end
end SFM
