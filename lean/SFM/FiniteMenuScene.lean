module

public import SFM.BaseFieldBuild
public import SFM.FiniteMenuInvoice
public import SFM.FiniteMenuInstall

/-!
# Physical forms for both measured terms of a scene

A local quotient is read at the four expanded addresses. The sort invoice
is deterministic. In addition to those addresses the installation needs
only the calibrated masks of the anchored instruction list.
-/

@[expose] public section
namespace SFM.BaseField.Scene
open Finset Kernels FiniteMenu FiniteMenu.Catalogue InternalPrice.PilotRoute
open scoped Classical
noncomputable section

variable {α ι B Z : Type} [DecidableEq α] [Fintype B] [DecidableEq B] [Fintype Z]
    {n : ℕ} (R : Scene α ι B Z) (P : Finset α) (l : List ι)
    (proj : Finset α → Addr n) {G : Global n} {h : List (Addr n)}

def location (S : Finset B) := proj (P ∪ PriceTransport.expand R.atom l R.label S)

def corners := Repair.four (R.location P l proj) R.F R.G

def rectangleForm :=
  let v := fun S => entry (R.location P l proj S)
  minus ((v R.F).combine (v R.G) 1 1)
    ((v (R.F ∩ R.G)).combine (v (R.F ∪ R.G)) 1 1)

theorem rectangle_eval (w : Addr n → ℝ) (off : ℝ) :
    (R.rectangleForm P l proj).eval w = R.gap (fun U => w (proj U)-off) P l := by
  simp only [rectangleForm,eval_minus,Form.eval_combine,eval_entry,location,Rat.cast_one,
    gap,Folds.gap,localTable,PriceTransport.quotient]
  ring

theorem rectangle_paid (hp : R.corners P l proj ⊆ h.toFinset) :
    (R.rectangleForm P l proj).Supported h := by
  have he {u : Addr n} (hu : u ∈ R.corners P l proj) : (entry u).Supported h :=
    entry_supported (List.mem_toFinset.mp (hp hu))
  exact minus_supported
    (Form.combine_supported (he (by simp [corners,Repair.four]))
       (he (by simp [corners,Repair.four])) _ _)
    (Form.combine_supported (he (by simp [corners,Repair.four]))
       (he (by simp [corners,Repair.four])) _ _)

theorem rectangle_mem (hs : G.Sized) : R.rectangleForm P l proj ∈ G.sums :=
  G.measured_sums (G.four ((by decide : 2 ≤ 16).trans hs.R))

namespace Design
variable {R l} (T : R.Design l)

def collect := T.collection.map Instruction.anchor

theorem collect_subset : T.collect ⊆ T.acts := by
  intro I hI
  obtain ⟨J,hj,rfl⟩ := List.mem_map.mp hI
  exact List.mem_map_of_mem (List.mem_append_right _ (List.mem_append_left _ hj))

theorem collect_cost : Schedule.cost T.collect n ≤ Schedule.cost T.acts n := by
  simp only [Schedule.cost,collect,acts,initial,List.map_append,List.sum_append]
  omega

structure Measured (G : Global n) (h : List (Addr n)) (t : Instruction α ι → ℝ) where
  M : Form (Addr n)
  L : Form (Addr n)
  memM : M ∈ G.aggregate
  memL : L ∈ G.sums
  paidM : M.Supported h
  paidL : L.Supported h
  exactM : ∀ (w : Addr n → ℝ) (off : ℝ),
    M.eval w = T.M (fun U => w (proj U)-off) P t
  exactL : ∀ (w : Addr n → ℝ) (off : ℝ),
    L.eval w = T.L (fun U => w (proj U)-off) t

variable {P} {d N : ℕ}

theorem measured (I : Invoice α (R.positions l * (R.keys.length+1)) d N)
    (he : ∀ f, I.value f = R.loss f P l)
    (hm : R.positions l * (R.keys.length+1) ≤ G.bound)
    (hd : 2^d ≤ G.bound) (hn : N ≤ G.bound)
    (hs : G.Sized) (hf : Listed G.numbers (2*R.h))
    (ht : Schedule.cost T.acts n ≤ G.bound)
    (hc : ∀ J ∈ T.acts, J.Capped n)
    (t : Instruction α ι → ℝ)
    (ha : ∀ J ∈ T.acts, J.physical R.atom proj (t J) ⊆ h)
    (hp : R.corners P l proj ⊆ h.toFinset) (hi : I.reads proj ⊆ h) :
    Nonempty (T.Measured P proj G h t) := by
  obtain ⟨r,hr,hr'⟩ := hf
  let B := Book.mk T.acts t
  let C := Book.mk T.collect t
  have hB := B.cost_mem R.atom proj hs hc ((Schedule.slots _ _ n).trans ht)
  have hC := C.cost_mem R.atom proj hs (fun J hj => hc J (T.collect_subset hj))
    ((Schedule.slots _ _ n).trans (T.collect_cost.trans ht))
  have pB := B.cost_paid R.atom proj ha
  have pC := C.cost_paid R.atom proj (fun J hj => ha J (T.collect_subset hj))
  refine ⟨⟨I.book proj (C.costForm R.atom proj) (R.rectangleForm P l proj) r,
    B.costForm R.atom proj,
    I.book_mem proj hs hm hd hn hC (R.rectangle_mem P l proj hs) hr, hB,
    I.book_paid proj hi pC (R.rectangle_paid P l proj hp),pB,?_,B.cost_eval R.atom proj⟩⟩
  intro w off
  rw [I.book_eval proj w off,he,C.cost_eval R.atom proj w off,R.rectangle_eval P l proj w off,hr']
  change _ + 16 * measuredBill _ _ t (T.collection.map Instruction.anchor) + _ = _
  rw [measuredBill_anchor]
  rfl

end Design
end
end SFM.BaseField.Scene
