module

public import SFM.FiniteMenuBound
public import SFM.FiniteMenuMass
public import SFM.FiniteMenuGrid

/-!
# Uniform lists for adaptively chosen arrays

Only the catalogue of admissible individual measurements and an upper
bound on the number of terms have to be fixed. Indices, multiplicities
and the order of sampling can change from one observed history to another.
All partial sums are paid using the same menu.
-/

@[expose] public section
namespace SFM.FiniteMenu

open Finset Kernels
open scoped Classical
noncomputable section

variable {Q ι : Type} {F G : Finset (Form Q)} {C : Finset ℚ} {d N : ℕ} {h : List Q}

theorem form_ext {a b : Form Q} (hc : a.constant = b.constant) (hf : ∀ q, a.coeff q = b.coeff q) :
    a = b := by
  cases a
  cases b
  simpa only [Form.mk.injEq] using And.intro hc (funext hf)

theorem totalForm_empty (f : ι → Form Q) : totalForm f ∅ = const 0 := by
  apply form_ext <;> simp [totalForm, const]

theorem totalForm_insert (f : ι → Form Q) (s : Finset ι) (i : ι) (hi : i ∉ s) :
    totalForm f (insert i s) = (f i).combine (totalForm f s) 1 1 := by
  apply form_ext <;> simp [totalForm, Form.combine, sum_insert hi]

theorem totalForm_mem {f : ι → Form Q} (hs : ∀ i, f i ∈ F)
    (hz : const 0 ∈ F) (ho : 1 ∈ C) (s : Finset ι) :
    totalForm f s ∈ expand F C s.card := by
  induction s using Finset.induction_on with
  | empty => simpa only [totalForm_empty, card_empty, expand] using hz
  | @insert i s hi ih =>
    rw [totalForm_insert f s i hi, card_insert_of_notMem hi]
    exact mem_step (subset_expand F C s.card (hs i)) ih ho ho

/-- A finite common stock for all mass lists, including every residual sum. -/
def totals (F : Finset (Form Q)) (N : ℕ) :=
  expand (insert (const 0) F) {1} N

theorem subset_totals (F : Finset (Form Q)) (N : ℕ) : F ⊆ totals F N :=
  fun _ ha => subset_expand _ _ _ (mem_insert_of_mem ha)

theorem total_le {f : ι → Form Q} (hs : ∀ i, f i ∈ F) (s : Finset ι)
    (hn : s.card ≤ N) : totalForm f s ∈ totals F N :=
  expand_mono _ _ hn (totalForm_mem (fun i => mem_insert_of_mem (hs i))
    (mem_insert_self ..) (mem_singleton_self _) s)

theorem masses_subset [Fintype ι] {f : ι → Form Q} (hs : ∀ i, f i ∈ F)
    (hn : Fintype.card ι ≤ N) : masses f ⊆ totals F N := by
  intro a ha
  rcases mem_union.mp ha with ha | ha
  · obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    exact subset_totals F N (hs i)
  · obtain ⟨s, _, rfl⟩ := mem_image.mp ha
    exact total_le hs s ((card_le_univ _).trans hn)

/-- The first stage is for measured coefficients, the second only adds
sign readings. The grid does not feed back into the coefficient alphabet. -/
def stock (F : Finset (Form Q)) (C : Finset ℚ) (d N n : ℕ) :=
  grid (totals (expand F C d) N) (n ^ 10) (n ^ 202)

theorem stock_measured (F : Finset (Form Q)) (C : Finset ℚ) (d N n : ℕ) :
    expand F C d ⊆ stock F C d N n :=
  (subset_totals _ N).trans (subset_grid _ _ _)

theorem stock_masses [Fintype ι] {f : ι → Form Q} (hs : ∀ i, f i ∈ expand F C d)
    (hn : Fintype.card ι ≤ N) (n : ℕ) : masses f ⊆ stock F C d N n :=
  (masses_subset hs hn).trans (subset_grid _ _ _)

/-- Every valid history-dependent branch can use the same stock.
The history support and the sign of the masses are checked separately. -/
theorem stock_draw [Fintype Q] [Fintype ι] (f : ι → Form Q) (n : ℕ)
    (hm : ∀ i, f i ∈ expand F C d) (hn : Fintype.card ι ≤ N)
    (hs : ∀ i, (f i).Supported h) (hg : stock F C d N n ⊆ G) :
    ∃ p : Policy Q (Menu.Signs ↥G) (Option ι) (menu G).Label h 0 (Fintype.card ι),
      ∀ (x : Q → ℝ), (∀ i, 0 ≤ (f i).eval x) → ∀ g : Option ι → ℝ,
        Simulation.payoff (menu G) x g p =
          if 0 < ∑ i, (f i).eval x then
            (∑ i, (f i).eval x * g (some i)) / (∑ i, (f i).eval x)
          else g none := by
  have hi := (stock_masses hm hn n).trans hg
  exact ⟨sample f G hi hs, sample_payoff f G hi hs⟩

theorem stock_precision [Fintype Q] [Fintype ι] {n : ℕ} {x y : Q → ℝ}
    (hn : 2 ≤ n) (hi : Fintype.card ι ≤ n + 1)
    (A B : ι → Form Q) (hg : stock F C d N n ⊆ G)
    (ha : ∀ i, A i ∈ expand F C d) (hb : ∀ i, B i ∈ expand F C d)
    (sa : ∀ i, (A i).Supported h) (sb : ∀ i, (B i).Supported h)
    (he : observe G x h = observe G y h) (px : ∀ i, 0 < (B i).eval x)
    (hx : ∀ i, |(A i).eval x / (B i).eval x| ≤ (n : ℝ) ^ 10)
    (hy : ∀ i, |(A i).eval y / (B i).eval y| ≤ (n : ℝ) ^ 10) :
    (∑ i, |(A i).eval x / (B i).eval x - (A i).eval y / (B i).eval y|) ≤
      1 / (n : ℝ) ^ 200 :=
  reading_precision hn hi A B hg (fun i => subset_totals _ N (ha i))
    (fun i => subset_totals _ N (hb i)) sa sb he px hx hy

end
end SFM.FiniteMenu
