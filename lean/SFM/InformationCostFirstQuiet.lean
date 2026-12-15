module

public import SFM.InformationCostFirst
public import SFM.InformationCostQuiet
public import SFM.FilterBirthRule

/-!
# Local checks at the birth and first quiet visit

All supported rows at an epoch's birth passed the ordinary guards.
The first quiet decision need not be reached. When reached, every row
in the stopped fiber sees the same public decision and the same
prospective slab plans.
-/

@[expose] public section
namespace SFM.InformationCost
open Finset Prior Resample Movement Ticks Information RelativeGain Budget
open scoped Classical
noncomputable section

variable {Ω Code Q α A R Y ι B σ τ ε L : Type}
    [Fintype B] [Fintype ι] [Fintype R] [Fintype L]

section Birth
variable {S : List Q → Type}
    {P : Kernels.Problem Ω Code Q A R Y S} {M : Macro ι Q R Y B σ τ S}
    {π : Kernels.Law Ω ι} {z : σ} {T : ℕ}
    {a : Point ι R B T} {r : State ι Q σ} {u : Stop (M.history P π z T)}

theorem Macro.Ready.passed (v : Ready P M π z T u a r) (D : Source ι Q σ ε)
    (hs : D.stores P π.sample M z) (X : L → ι → Bool) (c : Bool → L)
    (s : Scale) (n : ℕ) (hp : ∀ i, 0 < (r.rows v.positive).p i →
      ¬ FilterBirth.atNode X c s n D r i) :
    ∀ w, 0 < kernel (M.history P π z T).μ u.view a w →
      ¬ FilterBirth.fails (M.history P π z T) (bits Prod.fst X) c s n (u.time a) w := by
  intro w hw
  have he : (List.ofFn w.2).take (u.time a) = (List.ofFn a.2).take (u.time a) :=
    u.view_sound (positive_view u hw)
  rw [FilterBirth.replay_node P π z X c s n T D M hs _ r v.state v.positive w v.time he]
  exact hp _ (v.row_pos hw)

end Birth

namespace Source
variable [Fintype α] [DecidableEq α] {S : List (Finset α) → Type}
    (D : Source ι (Finset α) σ ε) (P : Kernels.Problem Ω Code (Finset α) A R Y S)
    (M : Macro ι (Finset α) R Y B σ τ S) (π : Kernels.Law Ω ι) (z : σ) (T : ℕ)
    (enabled quiet : State ι (Finset α) σ → Prop)
    (forecast : State ι (Finset α) σ → ι → Prop) (e : ε)
    (f : ι → Finset α → ℝ) (X : L → ι → Bool)
    (F : Finset (Kernels.Form (Finset α))) (s : Scale) (n : ℕ) (b : ℝ)
    (I : ℕ → State ι (Finset α) σ → Prop)

def quiet_at : Prop :=
  ∀ t < T, ∀ r, ∀ hr : r.positive, I t r → enabled r → quiet r →
    Nonempty (SlabVisit f X D F s n T b r hr (forecast r))

theorem first_test (hs : D.stores P π.sample M z) (initial : I 0 (State.initial π z))
    (h : M.maintains P π.sample False I T)
    (hQ : D.quiet_at T enabled quiet forecast f X F s n b I)
    (x : Point ι R B T) (hx : 0 < (M.history P π z T).μ.p x) :
    let u := D.first P M π z T enabled quiet e
    let lost := D.initial_loss P M π z T enabled quiet forecast e
    (∀ y, 0 < kernel (M.history P π z T).μ u.view x y → ¬ lost y) ∨
      Nonempty (FilterEpoch.Quiet (fun y => f y.1) (bits Prod.fst X) (D.log P M π z).erase
        F s n T b u x hx lost) := by
  let u := D.first P M π z T enabled quiet e
  rcases D.first_spec P M π z T enabled quiet e x with hcheck | ht
  · obtain ⟨r,hr,he,_,hq⟩ := D.checked_at P M π z T enabled quiet e hcheck
    have v : Macro.Ready P M π z T u x r := ⟨hx,hcheck.1.le,hr⟩
    obtain ⟨A⟩ := hQ _ hcheck.1 r v.positive (v.invariant initial h) he hq
    refine .inr ⟨v.quiet hs A ?_⟩
    intro y hy hl
    have hc := (v.same hy).state
    have hh := hl.2
    change M.readAt P π z T (fun _ => False) forecast (u.time y) y y.1 at hh
    rw [Macro.readAt,hc] at hh
    exact hh
  · left
    intro y hy hl
    have ht' : u.time y = u.time x := congrArg Prod.fst (positive_view u hy)
    exact (hl.1.1).ne (ht'.trans ht)

end Source
end
end SFM.InformationCost
