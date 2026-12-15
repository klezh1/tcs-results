module

public import SFM.MeasuredSampleRatio

/-!
# Composition of measured samplers

An intermediate real output denotes a supported affine form chosen from
the paid signs. Its numerical value is used only when stating a law.
The continuation formulation allows another measured program to use
such an output without giving the physical policy any real-valued reply.
-/

@[expose] public section
namespace SFM.MeasuredSample

open Finset Kernels FiniteMenu.Simulation SampleGrid
open scoped Classical
noncomputable section

abbrev Description (α Z : Type) := History α → (Table α → Z) → Prop

/-- A discrete value fixed on this branch of the compiler. -/
def Fixed {α Z : Type} (_ : History α) (v : Table α → Z) := ∃ z, v = fun _ => z

variable {α β Z Y : Type} [Fintype α] [DecidableEq α]
    {h : History α} {q q' d : ℕ} {D : Decoder α β} {R : Description α Z}
    {R' : Description α Y} {p r : Table α → Program α Z}

theorem Compiles.select {u : Table α → Z} (hu : Public h u)
    {v : Z → Goal α β} (hv : ∀ z, Compiles h q D (v z)) :
    Compiles h q D (fun f g => v (u f) f g) := by
  obtain ⟨U, hU⟩ := hu.finite
  obtain ⟨F, hF⟩ := hu.decode
  obtain ⟨E, b, hE⟩ := family (v := fun z : ↥U => v z.val) (fun z => hv z.val)
  refine ⟨F ∪ E, b, fun G hG l hl => ?_⟩
  obtain ⟨r, hr⟩ := hF G (union_subset_iff.mp hG).1 l hl
  choose a sa ha using fun i => hE i G (union_subset_iff.mp hG).2 l hl
  refine ⟨fun s => a ⟨u (r s), hU _⟩ s, fun _ => sa _ _, fun f hf g => ?_⟩
  rw [ha _ _ hf]
  exact congrArg (fun z => v z f g) (hr f)

/-- Run the program before any measured continuation. The continuation
must work with the addresses already paid by the program. -/
def Builds (h : History α) (q : ℕ) (R : Description α Z)
    (p : Table α → Program α Z) : Prop :=
  ∀ ⦃β : Type⦄ ⦃D : Decoder α β⦄ ⦃d : ℕ⦄ (K : Z → Goal α β),
    (∀ l, h ⊆ l → ∀ u : Table α → Z, R l u →
      Compiles l d D (fun f g => K (u f) f g)) →
    Compiles h (q + d) D (fun f g => Program.mean f (fun z => K z f g) (p f))

namespace Builds

theorem mono (hp : Builds h q R p) (hq : q ≤ q') : Builds h q' R p :=
  fun _ _ _ K hk => (hp K hk).mono (Nat.add_le_add_right hq _)

theorem congr (hp : Builds h q R p)
    (he : ∀ f, IsSubmodular f → ∀ g, Program.mean f g (p f) = Program.mean f g (r f)) :
    Builds h q R r :=
  fun _ _ _ K hk => (hp K hk).congr (fun f hf _ => he f hf _)

theorem done {v : Table α → Z} (hv : R h v) :
    Builds h q R (fun f => .done (v f)) := by
  intro β D d K hk
  exact (hk h (List.Subset.refl h) v hv).mono (Nat.le_add_left d q)

theorem fixed (z : Z) : Builds h q Fixed (fun _ => .done z) :=
  done (v := fun _ => z) ⟨z, rfl⟩

theorem of_public {v : Table α → Z} (hv : Public h v) :
    Builds h q Fixed (fun f => .done (v f)) := by
  intro β D d K hk
  exact (Compiles.select hv (v := K) fun z =>
    hk h (List.Subset.refl _) (fun _ => z) ⟨z, rfl⟩).mono (Nat.le_add_left d q)

theorem ask (a : Finset α) {k : Table α → ℝ → Program α Z}
    (hp : Builds (a :: h) q R (fun f => k f (f a))) :
    Builds h (q + 1) R (fun f => .ask a (k f)) := by
  intro β D d K hk
  rw [show q + 1 + d = q + d + 1 by omega]
  exact Compiles.ask a (hp K (fun l hl =>
    hk l (fun {_} hq => hl (List.mem_cons_of_mem a hq))))

theorem bind {k : Table α → Z → Program α Y}
    (hp : Builds h q R p)
    (hk : ∀ l, h ⊆ l → ∀ u, R l u → Builds l q' R' (fun f => k f (u f))) :
    Builds h (q + q') R' (fun f => Program.bind (k f) (p f)) := by
  intro β D d K hc
  simp only [Program.mean_bind, Nat.add_assoc]
  apply hp (fun z f g => Program.mean f (fun y => K y f g) (k f z))
  exact fun l hl u hu => hk l hl u hu K
    (fun t ht => hc t (fun {_} hq => ht (hl hq)))

theorem bind_fixed {k : Table α → Z → Program α Y}
    (hp : Builds h q Fixed p)
    (hk : ∀ l, h ⊆ l → ∀ z, Builds l q' R' (fun f => k f z)) :
    Builds h (q + q') R' (fun f => Program.bind (k f) (p f)) := by
  apply bind hp
  rintro l hl _ ⟨z, rfl⟩
  exact hk l hl z

theorem branch {e : Table α → Prop} [∀ f, Decidable (e f)]
    (he : Public h e) (hp : Builds h q R p) (hr : Builds h q R r) :
    Builds h q R (fun f => if e f then p f else r f) := by
  intro β D d K hk
  refine (Compiles.branch he (hp K hk) (hr K hk)).congr (fun f _ g => ?_)
  dsimp only
  split <;> rfl

theorem ratio {u v : Table α → ℝ} (hu : Measured h u) (hv : Measured h v)
    (hp : Builds h q R p) (hr : Builds h q R r) :
    Builds h q R (fun f => .toss (Program.fraction (u f) (v f))
      (Program.fraction_valid _ _) (p f) (r f)) :=
  fun _ _ _ K hk => Compiles.ratio hu hv (hp K hk) (hr K hk)

theorem half (hp : Builds h q R p) (hr : Builds h q R r) :
    Builds h q R (fun f => .toss (1/2) (by constructor <;> norm_num) (p f) (r f)) := by
  have he : Program.fraction (↑(1 : ℕ)) (↑(2 : ℕ)) = 1/2 := by
    norm_num [Program.fraction, min_def, max_def]
  simpa only [he] using ratio (Measured.nat h 1) (Measured.nat h 2) hp hr

theorem continue_fixed {v : Z → Goal α β} (hp : Builds h q Fixed p)
    (hv : ∀ l, h ⊆ l → ∀ z, Compiles l q' D (v z)) :
    Compiles h (q+q') D (fun f g => Program.mean f (fun z => v z f g) (p f)) := by
  apply hp v
  rintro l hl _ ⟨z, rfl⟩
  exact hv l hl z

theorem fixed_compiles (hp : Builds h q Fixed p) :
    Compiles h q (discrete α Z) (fun f g => Program.mean f g (p f)) :=
  hp.continue_fixed (q' := 0) (v := fun z _ g => g z)
    (fun _ _ z => Compiles.fixed _ _ z)

theorem measured_compiles {s : Table α → Program α ℝ} (hs : Builds h q Measured s) :
    Compiles h q (scalar α) (fun f g => Program.mean f g (s f)) :=
  hs (d := 0) (fun z _ g => g z) (fun _ _ _ hu => Compiles.measured hu)

end Builds
end
end SFM.MeasuredSample
