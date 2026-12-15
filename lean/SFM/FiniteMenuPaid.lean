module

public import SFM.FiniteMenuGlobal
public import SFM.LiveProgressObservation
public import SFM.FiniteMenuPaddingScale

/-!
# Paid aggregates from a fixed public set of rational coefficients

A sum may run over any finite type. Only its cardinality is charged to
the menu bound. All terms must use one public address history, and their
formulas must hold on the whole retained support.
-/

@[expose] public section
namespace SFM
open Finset Kernels FiniteMenu SlabSlack
open scoped Classical
noncomputable section

namespace FiniteMenu

def Listed (C : Finset ℚ) (x : ℝ) : Prop := ∃ q ∈ C, (q : ℝ) = x

theorem listed_cast {C : Finset ℚ} {q : ℚ} (h : q ∈ C) : Listed C q :=
  ⟨q, h, rfl⟩

theorem Global.listed_one {n : ℕ} (P : Global n) : Listed P.numbers 1 :=
  ⟨1, P.one, Rat.cast_one⟩

theorem Global.listed_zero {n : ℕ} (P : Global n) : Listed P.numbers 0 :=
  ⟨0, P.zero, Rat.cast_zero⟩

namespace Padding.Size
variable {n : ℕ} (D : Size n)

/-- Choose this list using the scale before looking at any prior. -/
def powers (E : Finset ℤ) : Finset ℚ := E.image fun i => (D.k : ℚ) ^ i

theorem listed (P : Global D.m) {E : Finset ℤ} (h : D.powers E ⊆ P.coefficients)
    {i : ℤ} (hi : i ∈ E) : Listed P.numbers (D.scale.p i) :=
  ⟨_, P.coefficient (h (mem_image_of_mem _ hi)), (D.rational i).symm⟩

end Padding.Size
end FiniteMenu

namespace LiveProgress.Reply.Paid
variable {Q : Type} [Fintype Q] {Ω : Type*} {ν : Law Ω} {f : Ω → Q → ℝ}
    {l k : List Q} {F G : Finset (Form Q)} {C : Finset ℚ} {u v : Ω → ℝ}

theorem mono (hu : Paid (ν := ν) (f := f) (l := l) F u) (h : F ⊆ G) :
    Paid (ν := ν) (f := f) (l := l) G u := by
  obtain ⟨a,ha,hs,he⟩ := hu
  exact ⟨a,h ha,hs,he⟩

theorem longer (hu : Paid (ν := ν) (f := f) (l := l) F u) (h : l ⊆ k) :
    Paid (ν := ν) (f := f) (l := k) F u := by
  obtain ⟨a,ha,hs,he⟩ := hu
  exact ⟨a,ha,support_mono hs (fun _ hi => h hi),he⟩

theorem congr (hu : Paid (ν := ν) (f := f) (l := l) F u)
    (h : ∀ o ∈ ν.support, u o = v o) :
    Paid (ν := ν) (f := f) (l := l) F v := by
  obtain ⟨a,ha,hs,he⟩ := hu
  exact ⟨a,ha,hs,fun o ho => (he o ho).trans (h o ho)⟩

theorem combine (hu : Paid (ν := ν) (f := f) (l := l) F u)
    (hv : Paid (ν := ν) (f := f) (l := l) F v)
    {a b : ℝ} (ha : Listed C a) (hb : Listed C b) :
    Paid (ν := ν) (f := f) (l := l) (step F C) (fun o => a * u o + b * v o) := by
  obtain ⟨x,hx,px,ex⟩ := hu
  obtain ⟨y,hy,py,ey⟩ := hv
  obtain ⟨a,ha,rfl⟩ := ha
  obtain ⟨b,hb,rfl⟩ := hb
  refine ⟨_,mem_step hx hy ha hb,Form.combine_supported px py _ _,fun o ho => ?_⟩
  rw [Form.eval_combine, ex o ho, ey o ho]

theorem scale (hu : Paid (ν := ν) (f := f) (l := l) F u)
    {a : ℝ} (ha : Listed C a) (hz : Listed C 0) :
    Paid (ν := ν) (f := f) (l := l) (step F C) (fun o => a * u o) :=
  (hu.combine hu ha hz).congr (fun _ _ => by simp)

theorem add (hu : Paid (ν := ν) (f := f) (l := l) F u)
    (hv : Paid (ν := ν) (f := f) (l := l) F v) (ho : Listed C 1) :
    Paid (ν := ν) (f := f) (l := l) (step F C) (fun o => u o + v o) :=
  (hu.combine hv ho ho).congr (fun _ _ => by simp)

variable {ι : Type*} [Fintype ι] {N : ℕ}

theorem total {z : ι → Ω → ℝ} (hz : ∀ i, Paid (ν := ν) (f := f) (l := l) F (z i))
    (hn : Fintype.card ι ≤ N) :
    Paid (ν := ν) (f := f) (l := l) (totals F N) (fun o => ∑ i, z i o) := by
  choose a ha hp he using hz
  let e := (Fintype.equivFin ι).symm
  refine ⟨_,total_le (f := a ∘ e) (fun i => ha (e i)) univ (by simpa using hn),
    total_supported (fun i => hp (e i)) _, fun o ho => ?_⟩
  rw [eval_total]
  exact Fintype.sum_equiv e _ _ (fun i => he (e i) o ho)

theorem weighted {z : ι → Ω → ℝ} (hz : ∀ i, Paid (ν := ν) (f := f) (l := l) F (z i))
    {w : ι → ℝ} (hw : ∀ i, Listed C (w i)) (h0 : Listed C 0)
    (hn : Fintype.card ι ≤ N) :
    Paid (ν := ν) (f := f) (l := l) (totals (step F C) N) (fun o => ∑ i, w i * z i o) :=
  total (fun i => (hz i).scale (hw i) h0) hn

end LiveProgress.Reply.Paid
end
end SFM
