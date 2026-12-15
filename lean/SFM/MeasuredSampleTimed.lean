module

public import SFM.MeasuredSampleMinor

/-!
# Quantitative compilation

Retain the worst-case number of ratio bits as well as the number of
queries. Finite unions of menus do not add to either path budget.
The continuation proof freezes a single finite tree and replays each
signal with its original probability.
-/

@[expose] public section
namespace SFM.MeasuredSample

open Finset Kernels PolicyTrace FiniteMenu.Simulation SampleGrid.Program
open scoped Classical
noncomputable section

variable {α β γ ι : Type} [Fintype α] [DecidableEq α]
    {h l : History α} {q b d e : ℕ} {D : Decoder α β} {v w : Goal α β}
    {E : Decoder α γ} {F : Forms α}

def Timed (h : History α) (q b : ℕ) (D : Decoder α β) (v : Goal α β) : Prop :=
  ∃ F : Forms α, Implements h q b D v F

namespace Timed

theorem compiles (hv : Timed h q b D v) : Compiles h q D v := by
  obtain ⟨F,hF⟩ := hv
  exact ⟨F,b,hF⟩

theorem mono (hv : Timed h q b D v) (hq : q ≤ d) (hb : b ≤ e) :
    Timed h d e D v := by
  obtain ⟨F,hF⟩ := hv
  exact ⟨F,hF.widen (Subset.refl _) hq hb⟩

theorem extend (hv : Timed h q b D v) (hl : h ⊆ l) : Timed l q b D v := by
  obtain ⟨F,hF⟩ := hv
  exact ⟨F,fun G hG t ht => hF G hG t (fun {_} hq => ht (hl hq))⟩

theorem congr (hv : Timed h q b D v) (he : ∀ f, IsSubmodular f → ∀ g, v f g = w f g) :
    Timed h q b D w := by
  obtain ⟨F,hF⟩ := hv
  refine ⟨F, fun G hG l hl => ?_⟩
  obtain ⟨p,hs,hp⟩ := hF G hG l hl
  exact ⟨p,hs,fun f hf g => (hp f hf g).trans (he f hf g)⟩

theorem family [Fintype ι] {v : ι → Goal α β} (hv : ∀ i, Timed h q b D (v i)) :
    ∃ F : Forms α, ∀ i, Implements h q b D (v i) F := by
  choose F hF using hv
  refine ⟨univ.biUnion F, fun i =>
    (hF i).widen (fun _ ha => mem_biUnion.mpr ⟨i, mem_univ _, ha⟩) le_rfl le_rfl⟩

theorem result {c : Table α → D.Code} (hc : Public h c)
    (hs : ∀ l, h ⊆ l → ∀ f, D.paid l (c f)) :
    Timed h q b D (fun f g => g (D.eval f (c f))) := by
  obtain ⟨F, hF⟩ := hc.decode
  refine ⟨F, fun G hG l hl => ?_⟩
  obtain ⟨r, hr⟩ := hF G hG l hl
  refine ⟨fun a => .output (c (r a)), fun a => ?_, fun f _ g => ?_⟩
  · rw [Safe]
    exact hs l hl _
  · rw [payoff, hr]

theorem fixed (h : History α) (q b : ℕ) (a : β) :
    Timed h q b (discrete α β) (fun _ g => g a) :=
  result (D := discrete α β) (Public.const h a) (fun _ _ _ => trivial)

theorem measured {u : Table α → ℝ} (hu : Measured h u) :
    Timed h q b (scalar α) (fun f g => g (u f)) := by
  obtain ⟨a, ha, hu⟩ := hu
  exact (result (D := scalar α) ha
      (fun _ hl f => FiniteMenu.support_mono (hu f).1 (fun _ hq => hl hq))).congr
    (fun f _ g => congrArg g (hu f).2)

theorem ask (a : Finset α) (hv : Timed (a :: h) q b D v) :
    Timed h (q+1) b D v := by
  obtain ⟨F, hv⟩ := hv
  refine ⟨F, fun G hG l hl => ?_⟩
  obtain ⟨p, hs, hp⟩ := hv G hG (a :: l) (List.cons_subset_cons a hl)
  refine ⟨fun _ => .query a p, fun _ => ?_, fun f hf g => ?_⟩
  · rw [Safe]; exact hs
  · rw [payoff]; exact hp f hf g

theorem branch {p : Table α → Prop} [∀ f, Decidable (p f)] (hp : Public h p)
    (hv : Timed h q b D v) (hw : Timed h q b D w) :
    Timed h q b D (fun f g => if p f then v f g else w f g) := by
  obtain ⟨F, hF⟩ := hp.decode
  obtain ⟨E, hE⟩ := hv
  obtain ⟨A, hA⟩ := hw
  refine ⟨F ∪ (E ∪ A), fun G hG l hl => ?_⟩
  obtain ⟨hF', hEA⟩ := union_subset_iff.mp hG
  obtain ⟨hE', hA'⟩ := union_subset_iff.mp hEA
  obtain ⟨r, hr⟩ := hF G hF' l hl
  obtain ⟨u, su, hu⟩ := hE G hE' l hl
  obtain ⟨z, sz, hz⟩ := hA G hA' l hl
  refine ⟨fun a => if p (r a) then u a else z a, fun a => ?_, fun f hf g => ?_⟩
  · dsimp only
    split
    · apply su
    · apply sz
  · simp only [hr]
    split
    · exact hu _ hf _
    · exact hz _ hf _

theorem select {Z : Type} {u : Table α → Z} (hu : Public h u)
    {v : Z → Goal α β} (hv : ∀ z, Timed h q b D (v z)) :
    Timed h q b D (fun f g => v (u f) f g) := by
  obtain ⟨U, hU⟩ := hu.finite
  obtain ⟨F, hF⟩ := hu.decode
  obtain ⟨E, hE⟩ := family (v := fun z : ↥U => v z.val) (fun z => hv z.val)
  refine ⟨F ∪ E, fun G hG l hl => ?_⟩
  obtain ⟨r, hr⟩ := hF G (union_subset_iff.mp hG).1 l hl
  choose a sa ha using fun i => hE i G (union_subset_iff.mp hG).2 l hl
  refine ⟨fun s => a ⟨u (r s), hU _⟩ s, fun _ => sa _ _, fun f hf g => ?_⟩
  rw [ha _ _ hf]
  exact congrArg (fun z => v z f g) (hr f)

theorem ratio {u u' : Table α → ℝ} {a a' : Goal α β} (hu : Measured h u) (hv : Measured h u')
    (ha : Timed h q b D a) (hb : Timed h q b D a') :
    Timed h q (b+1) D (fun f g => fraction (u f) (u' f) * a f g +
       (1 - fraction (u f) (u' f)) * a' f g) := by
  obtain ⟨F, hF⟩ := hu.coin hv
  obtain ⟨E, hE⟩ := ha
  obtain ⟨A, hA⟩ := hb
  refine ⟨F ∪ (E ∪ A), fun G hG l hl => ?_⟩
  obtain ⟨hF', hEA⟩ := union_subset_iff.mp hG
  obtain ⟨hE', hA'⟩ := union_subset_iff.mp hEA
  obtain ⟨r, hr⟩ := hF G hF' l hl
  obtain ⟨x, sx, hx⟩ := hE G hE' l hl
  obtain ⟨y, sy, hy⟩ := hA G hA' l hl
  refine ⟨fun z => .signal (r z) (fun t => if t then x z else y z),
    fun z => ?_, fun f hf g => ?_⟩
  · rw [Safe]
    intro t
    cases t
    · exact sy _
    · exact sx _
  · simp only [payoff, mix, hr, Bool.false_eq_true, ↓reduceIte, hx _ hf, hy _ hf]

theorem signal {r : Ratio (Finset α)} (hr : r.Supported h)
    {w : Bool → Goal α β} (hw : ∀ u, Timed h q b D (w u)) :
    Timed h q (b+1) D (fun f g => mix (r.prob f) (fun u => w u f g)) := by
  obtain ⟨A, ha⟩ := family hw
  refine ⟨insert r.num (insert r.den A), fun G hG l hl => ?_⟩
  obtain ⟨hn, he⟩ := insert_subset_iff.mp hG
  obtain ⟨hd, hA⟩ := insert_subset_iff.mp he
  choose p hp hp' using fun u => ha u G hA l hl
  let a := FiniteMenu.coin hn hd (FiniteMenu.support_mono hr.1 (fun _ hx => hl hx))
    (FiniteMenu.support_mono hr.2 (fun _ hx => hl hx))
  refine ⟨fun z => .signal a (fun u => p u z), fun z => ?_, fun f hf g => ?_⟩
  · rw [Safe]
    exact fun u => hp u z
  · rw [payoff]
    exact congrArg (mix (r.prob f)) (funext (fun u => hp' u f hf g))

theorem tree (p : Tree (FiniteMenu.menu F) D.Code h q b) (hs : Safe D.paid p)
    {k : β → Goal α γ}
    (hk : ∀ l, h ⊆ l → ∀ c, D.paid l c →
      Timed l d e E (fun f g => k (D.eval f c) f g)) :
    Timed h (q+d) (b+e) E (fun f g => payoff (FiniteMenu.menu F) f
      (fun c => k (D.eval f c) f g) p) := by
  induction p with
  | output y =>
    rw [Safe] at hs
    exact (hk _ (List.Subset.refl _) y hs).mono (Nat.le_add_left _ _) (Nat.le_add_left _ _)
  | @query h q b a next ih =>
    rw [Safe] at hs
    rw [Nat.succ_add]
    apply ask
    apply select (Public.observe F (a :: h)) (v := fun z f g =>
      payoff (FiniteMenu.menu F) f (fun c => k (D.eval f c) f g) (next z))
    exact fun z => ih z (hs z) (fun l hl => hk l (fun {_} hx => hl (List.mem_cons_of_mem _ hx)))
  | signal a next ih =>
    rw [Nat.succ_add]
    rw [Safe] at hs
    exact signal a.property (w := fun z f g =>
      payoff (FiniteMenu.menu F) f (fun c => k (D.eval f c) f g) (next z))
      (fun z => ih z (hs z) hk)

/-- The continuation is constructed using the paid *code* of the output.
Only the law on the right uses its real value. -/
theorem post (hv : Timed h q b D v) {k : β → Goal α γ}
    (hk : ∀ l, h ⊆ l → ∀ c, D.paid l c →
      Timed l d e E (fun f g => k (D.eval f c) f g)) :
    Timed h (q+d) (b+e) E (fun f g => v f (fun y => k y f g)) := by
  obtain ⟨F, ha⟩ := hv
  obtain ⟨p, hs, hp⟩ := ha F (Subset.refl _) h (List.Subset.refl _)
  exact (select (Public.observe F h) (v := fun z f g =>
      payoff (FiniteMenu.menu F) f (fun c => k (D.eval f c) f g) (p z))
      (fun z => tree (p z) (hs z) (k := k) hk)).congr
    (fun f hf g => hp f hf (fun y => k y f g))

theorem continue_fixed {v : Goal α β} (hv : Timed h q b (discrete α β) v)
    {k : β → Goal α γ} (hk : ∀ l, h ⊆ l → ∀ y, Timed l d e E (k y)) :
    Timed h (q+d) (b+e) E (fun f g => v f (fun y => k y f g)) :=
  hv.post (k := k) (fun l hl y _ => hk l hl y)

theorem map {v : Goal α β} (hv : Timed h q b (discrete α β) v) (k : β → γ) :
    Timed h q b (discrete α γ) (fun f g => v f (fun y => g (k y))) :=
  hv.post (d := 0) (e := 0) (k := fun y _ g => g (k y)) (fun l _ c _ => fixed l 0 0 (k c))


end Timed
end
end SFM.MeasuredSample

