module

public import SFM.InternalPriceInstallLookup

/-!
# From installed phases to the launch record

The number of cut outcomes summed over windows is no larger than the
installation price. A reused comparison may change its endpoints,
but all mask addresses and the winning phase come from its anchor.
-/

@[expose] public section
namespace SFM.InternalPrice.Install
open Finset FiniteMenu FiniteMenu.Catalogue BaseField PilotRoute
open scoped Classical
noncomputable section

variable {s : Budget.Scale} {n P : ℕ} {α ι W : Type} [Fintype W]
  {G : Global n}

omit [Fintype W] in
theorem cost_flat (a : W → List (Instruction α ι)) (n : ℕ) (u : List W) :
    Schedule.cost (u.flatMap a) n = (u.map fun w => Schedule.cost (a w) n).sum := by
  induction u with
  | nil => simp [Schedule.cost]
  | cons i u ih =>
    rw [List.flatMap_cons,List.map_cons,List.sum_cons,← ih]
    simp only [Schedule.cost,List.map_append,List.sum_append]

theorem cost_pool (a : W → List (Instruction α ι)) (n : ℕ) :
    Schedule.cost (pool a) n = ∑ w, Schedule.cost (a w) n := by
  rw [pool,cost_flat,Finset.sum_map_toList]

variable (S : Setup α ι W)
  (F : Family s n (fun w => (S.window w).acts)) (R : Reserve s n P)

include F R in
theorem cut_count : Fintype.card S.Address ≤ n := by
  have he : Schedule.cost (pool (fun w => (S.window w).acts)) n ≤ n :=
    Nat.cast_le.mp ((F.charge R).trans ((s.mono (by decide :
      (31999832:ℤ) ≤ 32000000)).trans_eq (s.unit.trans R.size)))
  rw [Fintype.card_sigma]
  rw [cost_pool] at he
  refine le_trans (sum_le_sum ?_) he
  exact fun w _ => Schedule.slots _ (S.window w).time n

include F R in
theorem cut_limit : Fintype.card S.Address ≤ n ^ 48 :=
  (cut_count S F R).trans (Nat.le_self_pow (by decide) _)

variable [DecidableEq α] {A : ι → Finset α} {proj : Finset α → Addr n}
    {a : List (Instruction α ι)} {l : List (Addr n)}
    (T : Lookup A proj a l)

include F R T in
theorem record (hs : G.Sized)
    (hk : ∀ w, ∀ I ∈ (S.window w).acts, I.anchor ∈ a)
    (ht : ∀ w, ∀ I ∈ (S.window w).acts, (S.window w).time I = T.phase I)
    (hp : ∀ w, Listed G.numbers (S.p w)) (hd : Listed G.numbers S.d⁻¹) :
    Nonempty (S.Record A proj G l) := by
  choose q hq he using hp
  obtain ⟨r,hr,hd⟩ := hd
  refine ⟨⟨hs,(cut_count S F R).trans G.ground_le,F.capped,?_,q,hq,he,r,hr,hd⟩⟩
  intro w I hI
  rw [ht w I hI]
  exact T.paid I (hk w I hI)

end
end SFM.InternalPrice.Install
