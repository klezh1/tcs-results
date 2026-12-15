module

public import SFM.MeasuredSamplePayoff
public import SFM.MeasuredSampleData
public import SFM.SampleGrid

/-!
# Compiling finite measured experiments

An answer may be a discrete output or a supported expression code for a
real value. Payment is enforced at *every* leaf, including impossible
branches. A common menu works for every submodular input and for all
prior histories containing the required addresses. The compiler receives
the current vector of supported signs and never receives the real table.
-/

@[expose] public section
namespace SFM.MeasuredSample

open Finset Kernels PolicyTrace FiniteMenu.Simulation
open scoped Classical
noncomputable section

section LeafSafety

variable {Ω Code Q A R Y Z : Type} {S : List Q → Type}
    {h : List Q} {q b d H : ℕ} {ok : List Q → Y → Prop}

def Safe (ok : List Q → Y → Prop) : {h : List Q} → {q b : ℕ} →
    Policy Q R Y S h q b → Prop
  | h, _, _, .output y => ok h y
  | _, _, _, .query _ k => ∀ r, Safe ok (k r)
  | _, _, _, .signal _ k => ∀ u, Safe ok (k u)

theorem Safe.widen {p : Policy Q R Y S h q b} (hs : Safe ok p)
    (hq : q ≤ d) (hb : b ≤ H) : Safe ok (MeasuredSample.widen p hq hb) := by
  induction p generalizing d H with
  | output z => rw [MeasuredSample.widen]; exact hs
  | query a k ih =>
    cases d with
    | zero => omega
    | succ d =>
      rw [MeasuredSample.widen, Safe]
      rw [Safe] at hs
      exact fun r => ih r (hs r) _ _
  | signal a k ih =>
    cases H with
    | zero => omega
    | succ H =>
      rw [MeasuredSample.widen, Safe]
      rw [Safe] at hs
      exact fun r => ih r (hs r) _ _

theorem Safe.bind (p : Policy Q R Z S h q b)
    (k : (l : List (Step Q R S)) → Z → Policy Q R Y S (addresses h l) d H)
    (hs : ∀ l z, Safe ok (k l z)) : Safe ok (MeasuredSample.bind p k) := by
  induction p with
  | output z =>
    rw [MeasuredSample.bind]
    exact (hs [] z).widen _ _
  | query a next ih =>
    rw [MeasuredSample.bind, Safe]
    exact fun r => ih r _ (fun l => hs (.query a r :: l))
  | @signal h _ _ s next ih =>
    rw [MeasuredSample.bind, Safe]
    exact fun u => ih u _ (fun l => hs (.signal h s u :: l))

theorem Safe.follows {P : Problem Ω Code Q A R Y S} {x : Ω} {p : Policy Q R Y S h q b}
    {z : Trace Q R Y S} (hs : Safe ok p) (hz : Follows P x p z) :
    ok (addresses h z.log) z.answer := by
  induction hz with
  | output y => rw [Safe] at hs; exact hs
  | query _ _ _ ih => rw [Safe] at hs; exact ih (hs _)
  | signal _ _ _ _ ih => rw [Safe] at hs; exact ih (hs _)

end LeafSafety

/-- What can be returned at a physical leaf and its mathematical meaning. -/
structure Decoder (α β : Type) where
  Code : Type
  eval : Table α → Code → β
  paid : History α → Code → Prop

variable {α β γ ι : Type}

def discrete (α β : Type) : Decoder α β :=
  ⟨β, fun _ c => c, fun _ _ => True⟩

def scalar (α : Type) [Fintype α] : Decoder α ℝ :=
  ⟨Form (Finset α), fun f c => c.eval f, fun h c => c.Supported h⟩

def pair (D : Decoder α β) (E : Decoder α γ) : Decoder α (β × γ) :=
  ⟨D.Code × E.Code, fun f c => (D.eval f c.1, E.eval f c.2),
    fun h c => D.paid h c.1 ∧ E.paid h c.2⟩

abbrev Goal (α β : Type) := Table α → (β → ℝ) → ℝ
abbrev Strategy (G : Forms α) (D : Decoder α β) (l : History α) (q b : ℕ) :=
  Menu.Signs ↥G → Tree (FiniteMenu.menu G) D.Code l q b

variable [Fintype α] [DecidableEq α]
    {h l : History α} {q b d H : ℕ} {D : Decoder α β} {v w : Goal α β}

def Implements (h : History α) (q b : ℕ) (D : Decoder α β) (v : Goal α β)
    (F : Forms α) : Prop :=
  ∀ G : Forms α, F ⊆ G → ∀ l : History α, h ⊆ l →
    ∃ p : Strategy G D l q b, (∀ r, Safe D.paid (p r)) ∧
      ∀ f, IsSubmodular f → ∀ g : β → ℝ,
        payoff (FiniteMenu.menu G) f (fun c => g (D.eval f c))
          (p (FiniteMenu.observe G f l)) = v f g

def Compiles (h : History α) (q : ℕ) (D : Decoder α β) (v : Goal α β) : Prop :=
  ∃ (F : Forms α) (b : ℕ), Implements h q b D v F

theorem Implements.widen {F E : Forms α} (hv : Implements h q b D v F)
    (hF : F ⊆ E) (hq : q ≤ d) (hb : b ≤ H) : Implements h d H D v E := by
  intro G hG l hl
  obtain ⟨p, hs, hp⟩ := hv G (hF.trans hG) l hl
  refine ⟨fun r => MeasuredSample.widen (p r) hq hb, fun r => (hs r).widen _ _,
    fun f hf g => ?_⟩
  rw [payoff_widen, hp f hf]

namespace Compiles

theorem mono (hv : Compiles h q D v) (hq : q ≤ d) : Compiles h d D v := by
  obtain ⟨F, b, hv⟩ := hv
  exact ⟨F, b, hv.widen (Subset.refl _) hq le_rfl⟩

theorem extend (hv : Compiles h q D v) (hl : h ⊆ l) : Compiles l q D v := by
  obtain ⟨F, b, hv⟩ := hv
  exact ⟨F, b, fun G hG t ht => hv G hG t (fun {_} hq => ht (hl hq))⟩

theorem congr (hv : Compiles h q D v) (he : ∀ f, IsSubmodular f → ∀ g, v f g = w f g) :
    Compiles h q D w := by
  obtain ⟨F, b, hv⟩ := hv
  refine ⟨F, b, fun G hG l hl => ?_⟩
  obtain ⟨p, hs, hp⟩ := hv G hG l hl
  exact ⟨p, hs, fun f hf g => (hp f hf g).trans (he f hf g)⟩

/-- All branches in a finite family may be implemented with the same
observation list and the same worst-case signal allowance. -/
theorem family [Fintype ι] {v : ι → Goal α β}
    (hv : ∀ i, Compiles h q D (v i)) :
    ∃ (F : Forms α) (b : ℕ), ∀ i, Implements h q b D (v i) F := by
  choose F b hF using hv
  refine ⟨univ.biUnion F, univ.sup b, fun i =>
    (hF i).widen (fun _ ha => mem_biUnion.mpr ⟨i, mem_univ _, ha⟩)
      le_rfl (le_sup (f := b) (mem_univ _))⟩

theorem result {c : Table α → D.Code} (hc : Public h c)
    (hs : ∀ l, h ⊆ l → ∀ f, D.paid l (c f)) :
    Compiles h q D (fun f g => g (D.eval f (c f))) := by
  obtain ⟨F, hF⟩ := hc.decode
  refine ⟨F, 0, fun G hG l hl => ?_⟩
  obtain ⟨r, hr⟩ := hF G hG l hl
  refine ⟨fun a => .output (c (r a)), fun a => ?_, fun f _ g => ?_⟩
  · rw [Safe]
    exact hs l hl _
  · rw [payoff, hr]

theorem fixed (h : History α) (q : ℕ) (a : β) :
    Compiles h q (discrete α β) (fun _ g => g a) :=
  result (D := discrete α β) (Public.const h a) (fun _ _ _ => trivial)

theorem measured {u : Table α → ℝ} (hu : Measured h u) :
    Compiles h q (scalar α) (fun f g => g (u f)) := by
  obtain ⟨a, ha, hu⟩ := hu
  exact (result (D := scalar α) ha
      (fun _ hl f => FiniteMenu.support_mono (hu f).1 (fun _ hq => hl hq))).congr
    (fun f _ g => congrArg g (hu f).2)

theorem ask (a : Finset α) (hv : Compiles (a :: h) q D v) :
    Compiles h (q+1) D v := by
  obtain ⟨F, b, hv⟩ := hv
  refine ⟨F, b, fun G hG l hl => ?_⟩
  obtain ⟨p, hs, hp⟩ := hv G hG (a :: l) (List.cons_subset_cons a hl)
  refine ⟨fun _ => .query a p, fun _ => ?_, fun f hf g => ?_⟩
  · rw [Safe]; exact hs
  · rw [payoff]; exact hp f hf g

theorem branch {p : Table α → Prop} [∀ f, Decidable (p f)] (hp : Public h p)
    (hv : Compiles h q D v) (hw : Compiles h q D w) :
    Compiles h q D (fun f g => if p f then v f g else w f g) := by
  obtain ⟨F, hF⟩ := hp.decode
  obtain ⟨E, d, hE⟩ := hv
  obtain ⟨A, b, hA⟩ := hw
  refine ⟨F ∪ (E ∪ A), max d b, fun G hG l hl => ?_⟩
  obtain ⟨hF', hEA⟩ := union_subset_iff.mp hG
  obtain ⟨hE', hA'⟩ := union_subset_iff.mp hEA
  obtain ⟨r, hr⟩ := hF G hF' l hl
  obtain ⟨u, su, hu⟩ := hE.widen hE' le_rfl (le_max_left d b) G (Subset.refl _) l hl
  obtain ⟨z, sz, hz⟩ := hA.widen hA' le_rfl (le_max_right d b) G (Subset.refl _) l hl
  refine ⟨fun a => if p (r a) then u a else z a, fun a => ?_, fun f hf g => ?_⟩
  · dsimp only
    split
    · apply su
    · apply sz
  · simp only [hr]
    split
    · exact hu _ hf _
    · exact hz _ hf _

end Compiles
end
end SFM.MeasuredSample
