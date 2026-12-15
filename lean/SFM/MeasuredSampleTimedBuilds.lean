module

public import SFM.MeasuredSampleTimed

/-!
# Quantitative continuation compiler for real-reply programs

Keep query and bit allowances separate even when running a measured
continuation. No cost is assigned to sign processing on the paid data.
-/

@[expose] public section
namespace SFM.MeasuredSample

open Finset Kernels FiniteMenu.Simulation SampleGrid
open scoped Classical
noncomputable section

variable {α β Z Y : Type} [Fintype α] [DecidableEq α]
    {h : History α} {q q' d b b' : ℕ} {D : Decoder α β} {R : Description α Z}
    {R' : Description α Y} {p r : Table α → Program α Z}

/-- Run the program before any measured continuation. The continuation
must work with the addresses already paid by the program. -/
def TimedBuilds (h : History α) (q b : ℕ) (R : Description α Z)
    (p : Table α → Program α Z) : Prop :=
  ∀ ⦃β : Type⦄ ⦃D : Decoder α β⦄ ⦃d m : ℕ⦄ (K : Z → Goal α β),
    (∀ l, h ⊆ l → ∀ u : Table α → Z, R l u →
      Timed l d m D (fun f g => K (u f) f g)) →
    Timed h (q + d) (b + m) D (fun f g => Program.mean f (fun z => K z f g) (p f))

namespace TimedBuilds

theorem mono (hp : TimedBuilds h q b R p) (hq : q ≤ q') (hb : b ≤ b') : TimedBuilds h q' b' R p :=
  fun _ _ _ _ K hk => (hp K hk).mono (Nat.add_le_add_right hq _) (Nat.add_le_add_right hb _)

theorem congr (hp : TimedBuilds h q b R p)
    (he : ∀ f, IsSubmodular f → ∀ g, Program.mean f g (p f) = Program.mean f g (r f)) :
    TimedBuilds h q b R r :=
  fun _ _ _ _ K hk => (hp K hk).congr (fun f hf _ => he f hf _)

theorem done {v : Table α → Z} (hv : R h v) :
    TimedBuilds h q b R (fun f => .done (v f)) := by
  intro β D d m K hk
  exact (hk h (List.Subset.refl h) v hv).mono (Nat.le_add_left d q) (Nat.le_add_left m b)

theorem fixed (z : Z) : TimedBuilds h q b Fixed (fun _ => .done z) :=
  done (v := fun _ => z) ⟨z, rfl⟩

theorem of_public {v : Table α → Z} (hv : Public h v) :
    TimedBuilds h q b Fixed (fun f => .done (v f)) := by
  intro β D d m K hk
  exact (Timed.select hv (v := K) fun z =>
    hk h (List.Subset.refl _) (fun _ => z) ⟨z, rfl⟩).mono (Nat.le_add_left d q) (Nat.le_add_left m b)

theorem ask (a : Finset α) {k : Table α → ℝ → Program α Z}
    (hp : TimedBuilds (a :: h) q b R (fun f => k f (f a))) :
    TimedBuilds h (q + 1) b R (fun f => .ask a (k f)) := by
  intro β D d m K hk
  rw [show q + 1 + d = q + d + 1 by omega]
  exact Timed.ask a (hp K (fun l hl =>
    hk l (fun {_} hq => hl (List.mem_cons_of_mem a hq))))

theorem bind {k : Table α → Z → Program α Y}
    (hp : TimedBuilds h q b R p)
    (hk : ∀ l, h ⊆ l → ∀ u, R l u → TimedBuilds l q' b' R' (fun f => k f (u f))) :
    TimedBuilds h (q + q') (b + b') R' (fun f => Program.bind (k f) (p f)) := by
  intro β D d m K hc
  simp only [Program.mean_bind, Nat.add_assoc]
  apply hp (fun z f g => Program.mean f (fun y => K y f g) (k f z))
  exact fun l hl u hu => hk l hl u hu K
    (fun t ht => hc t (fun {_} hq => ht (hl hq)))

theorem bind_fixed {k : Table α → Z → Program α Y}
    (hp : TimedBuilds h q b Fixed p)
    (hk : ∀ l, h ⊆ l → ∀ z, TimedBuilds l q' b' R' (fun f => k f z)) :
    TimedBuilds h (q + q') (b + b') R' (fun f => Program.bind (k f) (p f)) := by
  apply bind hp
  rintro l hl _ ⟨z, rfl⟩
  exact hk l hl z

theorem branch {e : Table α → Prop} [∀ f, Decidable (e f)]
    (he : Public h e) (hp : TimedBuilds h q b R p) (hr : TimedBuilds h q b R r) :
    TimedBuilds h q b R (fun f => if e f then p f else r f) := by
  intro β D d m K hk
  refine (Timed.branch he (hp K hk) (hr K hk)).congr (fun f _ g => ?_)
  dsimp only
  split <;> rfl

theorem ratio {u v : Table α → ℝ} (hu : Measured h u) (hv : Measured h v)
    (hp : TimedBuilds h q b R p) (hr : TimedBuilds h q b R r) :
    TimedBuilds h q (b+1) R (fun f => .toss (Program.fraction (u f) (v f))
      (Program.fraction_valid _ _) (p f) (r f)) :=
  by
    intro β D d m K hk
    rw [Nat.succ_add]
    exact Timed.ratio hu hv (hp K hk) (hr K hk)

theorem half (hp : TimedBuilds h q b R p) (hr : TimedBuilds h q b R r) :
    TimedBuilds h q (b+1) R (fun f => .toss (1/2) (by constructor <;> norm_num) (p f) (r f)) := by
  have he : Program.fraction (↑(1 : ℕ)) (↑(2 : ℕ)) = 1/2 := by
    norm_num [Program.fraction, min_def, max_def]
  simpa only [he] using ratio (Measured.nat h 1) (Measured.nat h 2) hp hr

theorem continue_fixed {v : Z → Goal α β} (hp : TimedBuilds h q b Fixed p)
    (hv : ∀ l, h ⊆ l → ∀ z, Timed l q' b' D (v z)) :
    Timed h (q+q') (b+b') D (fun f g => Program.mean f (fun z => v z f g) (p f)) := by
  apply hp v
  rintro l hl _ ⟨z, rfl⟩
  exact hv l hl z

theorem fixed_compiles (hp : TimedBuilds h q b Fixed p) :
    Timed h q b (discrete α Z) (fun f g => Program.mean f g (p f)) :=
  hp.continue_fixed (q' := 0) (b' := 0) (v := fun z _ g => g z)
    (fun _ _ z => Timed.fixed _ _ _ z)

theorem measured_compiles {s : Table α → Program α ℝ} (hs : TimedBuilds h q b Measured s) :
    Timed h q b (scalar α) (fun f g => Program.mean f g (s f)) :=
  hs (d := 0) (m := 0) (fun z _ g => g z) (fun _ _ _ hu => Timed.measured hu)

end TimedBuilds
end
end SFM.MeasuredSample
