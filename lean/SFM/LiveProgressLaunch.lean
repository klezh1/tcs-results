module

public import SFM.LiveProgressOffer
public import SFM.RelativeGainNode

/-!
# A probe at a controller state

The cost of a probe and its full word length are bounded separately.
It can therefore use the controller's single candidate type for the
actual current paid history. Its probability calculation uses the
inclusive memory, including exclusions made at the current state.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Slab LiveProgress PressureAssembly RelativeGain MeasuredSample RestrictionAudit
open LiveProgress.Frame.Windows.ProbeLayout InformationCost
open scoped Classical
noncomputable section

variable {n T : ℕ} {s : Budget.Scale}

theorem probe_size (hn : s.n = n) : 32 ≤ n := by
  have h := s.step_le (show (0 : ℤ) < 32000000 by decide)
  rw [s.unit, s.pzero, mul_one, hn] at h
  exact_mod_cast h

theorem probe_length (hn : s.n = n) (ι W : Type) [Fintype ι] [Fintype W]
    (hi : Fintype.card ι ≤ n) (hw : Fintype.card W ≤ n^44) :
    calls ι + LiveProgress.Frame.Windows.ProbeLayout.bits ι W + 1 ≤ n^50 := by
  have h := probe_size hn
  have h₁ : 0 < n := by omega
  have h₂ : n ≤ n^44 := Nat.le_self_pow (by decide) _
  refine (steps ι W (hi.trans h₂) hw).trans ?_
  calc
    _ ≤ 32 * n^44 := by omega
    _ ≤ n * n^44 := Nat.mul_le_mul_right _ h
    _ = n ^ 45 := by rw [mul_comm, ← pow_succ]
    _ ≤ n ^ 50 := Nat.pow_le_pow_right h₁ (by decide)

variable {Ω β σ ι W I γ δ : Type} [Fintype Ω] [Fintype σ] [Fintype ι]
    [Fintype W] [Fintype γ] [Fintype δ] [DecidableEq γ] [DecidableEq δ]
    [DecidableEq W] [DecidableEq ι] [LinearOrder β] {H : Ground n → Type}
    (M : FiniteMenu.Global n) (x : Ω → {f : SetAt n → ℝ // IsSubmodular f})
    (B : Type) [Fintype B] (u : Node T Ω H) (hu : u.positive)
    {g : Ground n} (E : Epoch g Ω) (ha : E.admitted (u.rows hu) s)
    {D : Layout (Fin E.restriction.size) ι σ} {r : Fin E.restriction.size ↪ β}
    {t : Slab.Scale ι}
    (C : Site.Reached (supported (u.rows hu) E.keep (E.retained_pos _ s ha))
      (fun a => (x a).val) M.target u.paid E.restriction D)
    (V : C.site.Measurements r t)
    {A : V.frame.Windows W} {h : V.frame.Positive}
    {J : I → Type} {S : ∀ i, V.frame.Setting (J i)}
    {L : Side (Fin E.restriction.size) ι W γ} {R : Side (Fin E.restriction.size) ι W δ}
    {N : ℕ} {q : ℝ} (P : A.ProbeLayout h S L R N q)

theorem offer_probe (hn : s.n = n) (ht : ((source T Ω H).now u).time ≤ T)
    (hb : ∃ b, ∀ a, E.keep a ↔ ∀ j, b ≤ j → j ≤ ((source T Ω H).now u).time →
      ¬ ((source T Ω H).now u).fresh j a)
    (hs : E.Stable (fun a => designated (x a).val) (u.rows hu) s)
    (hp : ∀ U ∈ complete D E.restriction.labels, U ∈ u.paid)
    (hW : Fintype.card W ≤ M.bound) (hw : Fintype.card W ≤ n^44)
    (hd : ∀ k, ∃ a ∈ M.numbers, A.prob k = (a : ℝ))
    (hc : ∀ z v k, (rectangle (A.pre k) (Interleave.cover D.A (L.atoms z k))
      (Interleave.cover D.A (R.atoms v k))).Supported (available E.restriction.labels u.paid)) :
    P.Launched s (testsAt M x B s u hu) := by
  let d := (source T Ω H).now u
  have he : d.weight d.time = u.weight := (source T Ω H).now_weight u
  obtain ⟨b,hb⟩ := hb
  obtain ⟨p,hh⟩ := E.launch_supported ha x M C V P d.weight d.fresh
    (Draw := B) (Data := Unit) (fun _ _ _ _ _ => ()) hn ht
    (by rw [he]; exact fun _ => rfl) (by rw [he]; exact hu.1)
    ⟨b,fun a _ => hb a⟩ hs hp hW hd hc
  rw [he] at hh
  have hi : (Fintype.card ι : ℝ) ≤ s.n := by
    rw [hn]
    refine (card_atoms D).trans ?_
    rw [Fintype.card_fin]
    exact_mod_cast E.restriction.size_le
  have hl := probe_length hn ι W (by rw [hn] at hi; exact_mod_cast hi) hw
  obtain ⟨h₁,h₂⟩ := admissible s ι hi
  let k := fun z => Candidate.physical (M.observation.exactProblem IsSubmodular)
    x B s (n^50) u hu (p z) C.site.incumbent (calls ι) le_rfl h₁ h₂ hl
  exact hh.extend k (fun _ => le_rfl) (fun _ => le_rfl)

end
end SFM.Prior.Control
