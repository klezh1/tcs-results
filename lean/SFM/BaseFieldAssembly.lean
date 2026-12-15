module

public import SFM.BaseFieldPullback
public import SFM.LiveProgressProfile

/-!
# Activation estimates and the live primary theorem

The retained frame sees the original bank on the reset vertices through
its actual representative map. The measured test of a family, the chosen
threshold for each kept cell and the geometric certificate for a short
cell are the only per-family inputs. The global split, nonnegativity,
activation losses and omitted costs follow from these data.
-/

@[expose] public section
namespace SFM.BaseField.Windows
open Finset Widths Folds Slab SlabSlack LiveProgress
open scoped Classical
noncomputable section

variable {α ι σ β Ω E I V : Type*} {H : Type}
  [Fintype α] [Fintype ι] [Fintype σ] [DecidableEq α] [DecidableEq ι]
  [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β} {t : Scale ι}
  [Fintype I] {J : I → Type*} [Fintype V] [Fintype H] [DecidableEq H]
  {A : Frame D r t Ω} {s : Budget.Scale} {T : Tests E} {h : A.Positive}
  {S : ∀ i, A.Setting (J i)} {μ : V → V → ℝ} {n : ℕ} {a ζ ε : ℝ}

abbrev Fiber {W : Type} (classify : W → Option H) (i : Option H) :=
  {w // classify w = i}

set_option maxHeartbeats 1000000 in
theorem frame_primary
    (bank : Bank μ a ζ n) (e : ι → V) (q : V → ℝ) (hq : q ∘ e = D.q)
    (he : 0 ≤ ε) (he' : ε < 1) (hz : 0 < ζ)
    (G : Grids (Fintype.card V) n)
    (hg : ∀ d, Grid (grid G d) D.q (pull bank ε e d))
    (classify : Index ζ G → Option H)
    (B : ∀ i, A.Windows (Fiber classify (some i)))
    (u coef : H → ℝ)
    (hu : ∀ i (w : Fiber classify (some i)), u i = height ζ w.val.1)
    (hc : ∀ o ∈ A.ν.support, ∀ i (w : Fiber classify (some i)),
      Chosen (grid G w.val.1) D.q (pull bank ε e w.val.1) w.val.2 (u i)
        ((B i).prob w) ((B i).mass w o) (Competitor.table D.A (A.V o).f))
    (point : σ → ℝ) {h₀ δ : ℝ} (h₀n : 0 ≤ h₀) (hs : 2 * h₀ ≤ δ)
    (hsl : h₀ ≤ s.p (-320) * t.w)
    (ho : ∀ o ∈ A.ν.support, ∀ w : Fiber classify none,
      0 < piece D.q G (Competitor.table D.A (A.V o).f) (pull bank ε e) w.val →
      Short D point h₀ δ (grid G w.val.1) w.val.2 (height ζ w.val.1))
    (cost : 2 * ∑ i, coef i ≤ s.p 32)
    (factor : 2 * (Fintype.card (Direction (Fintype.card V) n) : ℝ) ≤ s.p 1)
    (trials : ∀ i, (B i).PrimaryTest s T h S (u i) (coef i)) :
    A.Primary s T h S (A.integral (fun z => primaryMap bank ε q z ∘ e)) := by
  let value (w : Index ζ G) (o : Ω) :=
    piece D.q G (Competitor.table D.A (A.V o).f) (pull bank ε e) w
  let omitted (o : Ω) := ∑ w : Fiber classify none, value w.val o
  have hf (o : Ω) := Competitor.table_submodular D.A (A.V o).submodular
    (Competitor.partition_of_perm D (.refl _)).separate
  have hn (w : Index ζ G) (o : Ω) : 0 ≤ value w o := profile_nn (hf o) _ _ _ _ _
  refine .families B u coef (fun _ w o => value w.val o) omitted _
    ?_ (fun o _ _ w => hn w.val o) (fun o _ => sum_nonneg fun w _ => hn w.val o)
    ?_ ?_ cost factor trials
  · intro o _
    exact pull_split bank e q D.q hq he he' hz
      (show Competitor.table D.A (A.V o).f ∅ = 0 by simp [Competitor.table, (A.V o).normalized])
      G hg classify
  · intro o hon i w
    have ht := (hc o hon i w).rounded (hf o)
    rw [hu i w] at ht ⊢
    exact ht.1
  · intro o hon
    exact short_bound (A.V o) hz _ (pull_bound bank e he he' hz) G
      (fun w : Fiber classify none => w.val) Subtype.val_injective point h₀n hs hsl (ho o hon)

end
end SFM.BaseField.Windows
