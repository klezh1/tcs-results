module

public import SFM.FiniteMenuSchedule
public import SFM.InternalPricePilotRecord

/-!
# The installed ledger on a public word

The menu is fixed before drawing the word. Every decoded letter
returns legal phases, an exact affine transport bill and paid corners.
Only exceeding the analytic bill contributes to the alarm estimate.
-/

@[expose] public section
namespace SFM.FiniteMenu.Schedule
open Finset Kernels Parameters Catalogue PriceTransport BaseField InternalPrice.PilotRoute
open scoped Classical
noncomputable section

variable {n : ℕ} {α ι : Type} {G : Global n} (a : List (Instruction α ι))

def cost (n : ℕ) := (a.map (fun I => I.overhead (repeats n))).sum

theorem slots (t : Instruction α ι → ℝ) (n : ℕ) :
    Fintype.card (Book.mk a t).Address ≤ cost a n := by
  let B := Book.mk a t
  change Fintype.card B.Address ≤
    (B.acts.map (fun I => I.overhead (repeats n))).sum
  have he : (∑ i, (B.instr i).overhead (repeats n)) =
      (B.acts.map (fun I => I.overhead (repeats n))).sum := by
    change ∑ i, ((fun I : Instruction α ι => I.overhead (repeats n)) ∘ B.acts.get) i = _
    rw [← Fin.sum_ofFn, ← List.map_ofFn, List.ofFn_get]
  rw [Fintype.card_sigma, ← he]
  refine sum_le_sum fun i _ => ?_
  change Fintype.card (Fin (B.pilot i).len × Bool) ≤ _
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Book.pilot,
    Instruction.length, Instruction.overhead, Board.overhead, Nat.succ_mul]
  change (B.instr i).passes * 2 ≤ _ + 4 * (B.instr i).passes
  omega

theorem passes {I : Instruction α ι} (hI : I ∈ a) (n : ℕ) :
    I.passes ≤ cost a n := by
  have ht : I.overhead (repeats n) ≤ cost a n :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨I,hI,rfl⟩)
  rw [Instruction.overhead, Board.overhead, Nat.succ_mul] at ht
  change _ + 4*I.passes ≤ _ at ht
  omega

structure Fits (G : Global n) : Prop where
  input : 0 < n
  sized : G.Sized
  capacity : Parameters.capacity n ≤ G.bound
  length : a.length ≤ n^50
  charge : cost a n ≤ G.bound
  steps : ∀ I ∈ a, Fintype.card I.X * I.passes + 2 ≤ n^64
  heights : ∀ I ∈ a, I.Capped n

namespace Fits
variable {a} (u : Fits a G)

def draw : Lottery (law a n) G.letters :=
  Lottery.ofBound _ (count a u.input u.capacity u.length u.steps)

variable [DecidableEq α] (A : ι → Finset α) (proj : Finset α → Addr n)
  {l : List (Addr n)}

def reads (i : Fin G.letters) := addresses a A proj (u.draw.decode i)

theorem size (i : Fin G.letters) : (u.reads A proj i).length = cost a n :=
  address_count a A proj _

theorem bounded {w : Addr n → ℝ} {off : ℝ}
    (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hf : IsSubmodular (fun U => w (proj U) - off)) :
    (∑ i, u.draw.law.p i *
      (if alarm a A (u.draw.decode i) (fun U => w (proj U) - off) then 1 else 0)) ≤
        (a.length : ℝ) * Parameters.error n := by
  exact (u.draw.mean (fun z => if alarm a A z (fun U => w (proj U) - off) then 1 else 0)).trans_le
    (error_bound a A u.input ha hf)

theorem install (i : Fin G.letters) (hl : u.reads A proj i ⊆ l) :
    ∃ t : Menu.Signs G.I → Instruction α ι → ℝ,
      (∀ v, let B := Book.mk a (t v)
            B.costForm A proj ∈ G.sums ∧ (B.costForm A proj).Supported l ∧
            ∀ I ∈ a, I.physical A proj (t v I) ⊆ l) ∧
      ∀ (w : Addr n → ℝ) (off : ℝ),
        let f := fun U => w (proj U) - off
        let v := observe G.target w l
        let B := Book.mk a (t v)
        (∀ I ∈ a, I.phase (t v I)) ∧
        (B.costForm A proj).eval w = measuredBill A f (t v) a ∧
        (¬ alarm a A (u.draw.decode i) f → (B.costForm A proj).eval w ≤ bill A f a) := by
  obtain ⟨t,hp,he⟩ := select a A proj u.sized u.heights
    (fun _ hI => (passes a hI n).trans u.charge) _ hl
  refine ⟨t, fun v => ?_, fun w off => ?_⟩
  · let B := Book.mk a (t v)
    exact ⟨B.cost_mem A proj u.sized u.heights ((slots a _ n).trans u.charge),
      B.cost_paid A proj (hp v),hp v⟩
  · intro f v B
    refine ⟨fun I hI => ?_,B.cost_eval A proj w off,fun ha => ?_⟩
    · rw [show t v I = _ from he w off I hI]
      exact legal a A (u.draw.decode_mem i) f I hI
    rw [B.cost_eval A proj w off]
    refine bill_le fun I hI => ?_
    rw [show B.time I = _ from he w off I hI]
    exact le_of_not_gt (fun hb => ha ⟨⟨I,List.mem_toFinset.mpr hI⟩,hb⟩)

end Fits
end
end SFM.FiniteMenu.Schedule
