module

public import SFM.FiniteMenuSlabList

/-!
# Winning a slab-pair test under one fixed menu

The finite sign menu depends only on an upper bound on the number of
elements and the physical address type. Instructions may depend on
the layout, on the prior and on previously observed signs. In particular
even a corrected minimization on a set picked from the layout needs
no new kind of observation.
-/

@[expose] public section
namespace SFM.FiniteMenu.ForSlab

open Finset Kernels Transfer Slab SlabLocal Interleave
open scoped Classical
noncomputable section

variable {Q O I α ι σ β : Type} [Fintype Q]
  {n : ℕ} {F : Finset (Form Q)}

theorem greatest_under [Fintype I] [Nonempty I] (x : O → Q → ℝ) (q : Q)
    (p : I → Form Q) (hm : ∀ i j, (p i).combine (p j) 1 (-1) ∈ F) :
    Read F x 1 (fun _ h => ∀ i, (p i).Supported h)
      (fun o _ j => ∀ i, (p i).eval (x o) ≤ (p j).eval (x o)) := by
  let a (e : I × I) := (p e.1).combine (p e.2) 1 (-1)
  let ok (v : Menu.Signs ↥F) (j : I) := ∀ i, (v ⟨_, hm j i⟩).1 = true
  let pick (v : Menu.Signs ↥F) :=
    if h : ∃ j, ok v j then h.choose else Classical.arbitrary I
  refine ⟨.query q (fun v => .output (pick v)), fun o h ho => ?_⟩
  let v := observe F (x o) (q :: h)
  have hs (i : I) : (p i).Supported (q :: h) :=
    support_mono (ho i) (fun _ ht => List.mem_cons_of_mem _ ht)
  have he (j : I) : ok v j ↔ ∀ i, (p i).eval (x o) ≤ (p j).eval (x o) := by
    apply forall_congr'
    intro i
    have hp : (a (j,i)).Supported (q :: h) := Form.combine_supported (hs j) (hs i) _ _
    rw [show v _ = _ from observe_form (hm j i) hp (x o)]
    simp only [Form.eval_combine, Rat.cast_neg, Rat.cast_one, one_mul, neg_one_mul,
      decide_eq_true_eq, ← sub_eq_add_neg, sub_nonneg]
  obtain ⟨j, _, hj⟩ := exists_max_image univ (fun i => (p i).eval (x o)) univ_nonempty
  have hgood : ∃ j, ok v j := ⟨j, (he j).mpr (fun i => hj i (mem_univ i))⟩
  exact (he (pick v)).mp (by unfold pick; rw [dite_eq_left hgood]; exact hgood.choose_spec)

variable [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι] [LinearOrder β]
  {D : Layout α ι σ} {r : α ↪ β} (hn : Fintype.card α ≤ n) (hF : list Q n ⊆ F)
  (x : O → Q → ℝ) (φ : Finset α → Q) (V : O → Visit D r)

include hn hF

/-- Compute one upper or lower envelope value at any fixed local set. -/
theorem measure_target (B C : Finset α) (u : SignOracle.Task C) :
    Read F x (calls C.card) (fun o _ => Realizes φ (x o) (V o))
      (fun o h q => q ∈ h ∧ x o q - x o (φ B) =
        SignOracle.target (SignBase.minor (Slab.inclusion C) (V o).f B) u) := by
  let a (S : Finset C) := φ (B ∪ (SignOracle.project u S).map (Slab.inclusion C))
  let M := SignMenu.menu C
  obtain ⟨p, hp⟩ := SignMenu.cubic_plan C
  have hC : Fintype.card C ≤ n := by rw [Fintype.card_coe]; exact (card_le_univ C).trans hn
  let e := projected hC hF a (some (φ B))
  let t := e.plan [] p
  rw [calls, ← Fintype.card_coe C]
  refine ⟨.query (φ B) (fun _ => appendQuery a (fun S _ => a S) t), fun o h ho => ?_⟩
  let g := SignBase.minor (Slab.inclusion C) (V o).f B
  have ha : localTable a (some (φ B)) (x o) = g ∘ SignOracle.project u := by
    funext S
    rw [local_some, Function.comp_apply]
    unfold a g SignBase.minor
    rw [ho _, ho _]
    ring
  have hg : IsSubmodular (g ∘ SignOracle.project u) :=
    SignOracle.project_submodular (SignBase.minor_submodular _ (V o).submodular _) _
  obtain ⟨_, _, _, he⟩ := e.plan_finish (k := []) (h := φ B :: h) (x o) (by simp)
    (offset_paid List.mem_cons_self) p
  rw [ha, SignOracle.finish_run (obs := fun y l => M.restrictSigns l (M.signs y))] at he
  dsimp only
  rw [SignOracle.finish, finish_append]
  dsimp only
  refine ⟨List.mem_cons_self, ?_⟩
  rw [← local_some a, ha, show (SignOracle.finish (observe F) (x o) (φ B :: h) t).2 = _ from he]
  exact SignOracle.projected_minimum u (hp _ hg)

theorem measure_coordinate (s : σ) (i : D.region s) :
    Read F x (4 * calls (D.region s).card) (fun o _ => Realizes φ (x o) (V o))
      (fun o h c => PricePaid (x o) h c ((V o).b i)) := by
  let : Inhabited Q := ⟨φ ∅⟩
  obtain ⟨B, C, h, hs, hb⟩ := atom_position D.A r (D.start s) (D.atoms s) i.property
  let j : C := ⟨i, h⟩
  let R := (Slab.inclusion C).trans r
  let T := univ.filter fun z : C => R z < R j
  let t (b : Bool × Bool) : SignOracle.Task C := (b.2, if b.1 then insert j T else T)
  let P (b : Bool × Bool) (o : O) (l : List Q) (q : Q) := q ∈ l ∧
    x o q - x o (φ B) = SignOracle.target (SignBase.minor (Slab.inclusion C) (V o).f B) (t b)
  have hp := Read.tabulate (F := F) (x := x) (pre := fun o _ => Realizes φ (x o) (V o))
    P (fun _ _ _ _ h => h) (fun _ _ _ _ _ he hp => ⟨he _ hp.1, hp.2⟩)
    (fun b => (measure_target hn hF x φ V B C (t b)).more (calls_mono (card_le_card hs)))
  rw [Fintype.card_prod, Fintype.card_bool] at hp
  apply hp.strengthen (fun _ _ he => he)
  intro o _ l c _ _ hc
  constructor
  · exact Form.combine_supported
      (difference_supported (hc (true,true)).1 (hc (false,true)).1)
      (difference_supported (hc (true,false)).1 (hc (false,false)).1) _ _
  · rw [hb _ _ (D.region_lift (V o).lift s), atomBase, SignBase.canonical_split, amount,
      Form.eval_combine, eval_difference, eval_difference, Rat.cast_one, one_mul, one_mul]
    have h₁ := (hc (true,true)).2
    have h₂ := (hc (false,true)).2
    have h₃ := (hc (true,false)).2
    have h₄ := (hc (false,false)).2
    simp only [SignBase.greedyOn, t, T, R, j, Bool.false_eq_true, ↓reduceIte,
      SignOracle.target] at h₁ h₂ h₃ h₄ ⊢
    linarith only [h₁,h₂,h₃,h₄]

theorem measure_prices (s : σ) :
    Read F x ((D.region s).card * (4 * calls (D.region s).card))
      (fun o _ => Realizes φ (x o) (V o))
      (fun o h (c : D.region s → Price Q) => ∀ i, PricePaid (x o) h (c i) ((V o).b i)) := by
  let : Inhabited Q := ⟨φ ∅⟩
  have hp := Read.tabulate (F := F) (x := x) (pre := fun o _ => Realizes φ (x o) (V o))
    (I := ↥(D.region s)) (Y := Price Q)
    (fun i o h c => PricePaid (x o) h c ((V o).b i))
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ he hp => ⟨support_mono hp.1 he, hp.2⟩)
    (measure_coordinate hn hF x φ V s)
  rw [Fintype.card_coe] at hp
  exact hp

variable (s : σ) (c : D.region s → Price Q)

/-- A compiled minimum on the local ground set is valid for every row,
including a row whose hidden prices tie at several minimizing sets. -/
theorem measure_pair (e : pairs D s) :
    Read F x (calls (D.region s).card)
      (fun o h => Realizes φ (x o) (V o) ∧ ∀ i, PricePaid (x o) h (c i) ((V o).b i))
      (fun o h W => (score φ D s c W).Supported h ∧
        (score φ D s c W).eval (x o) = directed (V o) s e) := by
  let π := pin e.val.1 e.val.2
  let b := location φ D s ∘ π
  let g := charges φ D s c ∘ π
  obtain ⟨p, hp⟩ := Local.universal_minimum (region_size D s hn) (included hF) b g
    (fun W => Local.shifts_of_mem (charges_mem φ D s c hn (π W)))
  let q := φ (D.start s)
  rw [calls, ← Fintype.card_coe (D.region s)]
  refine ⟨.query q (fun _ => appendQuery b (fun X _ => π X) p), fun o l ho => ?_⟩
  let u := SignOracle.finish (observe F) (x o) (q :: l) p
  have hl (i : D.region s) : PricePaid (x o) (q :: l) (c i) ((V o).b i) :=
    ⟨support_mono (ho.2 i).1 (fun _ he => List.mem_cons_of_mem _ he), (ho.2 i).2⟩
  have hs (X) : (g X).Supported (q :: l) :=
    charges_paid (φ := φ) List.mem_cons_self hl _
  have he : (fun X => x o (b X) - (g X).eval (x o)) = table (V o) s ∘ π :=
    funext fun X => score_value ho.1 (h := l) ho.2 (π X)
  have hmin := hp (x o) (q :: l) hs
  rw [he] at hmin
  have hval := pin_value (pairs_ne e.property) (hmin (pin_submodular (table_submodular _ _) _ _))
  dsimp only
  rw [SignOracle.finish, finish_append]
  dsimp only
  constructor
  · apply Form.combine_supported (entry_supported List.mem_cons_self)
    exact support_mono (hs u.2) fun t ht =>
      List.mem_cons_of_mem _ (finish_contains (observe F) (x o) (q :: l) p t ht)
  · rw [SlabLocal.score, Form.eval_combine, eval_entry, Rat.cast_neg, Rat.cast_one, one_mul,
      neg_one_mul, ← sub_eq_add_neg, score_value ho.1 (h := l) ho.2]
    exact hval

theorem measure_pairs :
    Read F x ((pairs D s).card * calls (D.region s).card)
      (fun o h => Realizes φ (x o) (V o) ∧ ∀ i, PricePaid (x o) h (c i) ((V o).b i))
      (fun o h (W : ↥(pairs D s) → Finset (D.region s)) => ∀ e,
        (score φ D s c (W e)).Supported h ∧
        (score φ D s c (W e)).eval (x o) = directed (V o) s e) := by
  have hp := Read.tabulate (F := F) (x := x) (I := ↥(pairs D s)) (Y := Finset (D.region s))
    (pre := fun o h => Realizes φ (x o) (V o) ∧ ∀ i, PricePaid (x o) h (c i) ((V o).b i))
    (fun e o h W => (score φ D s c W).Supported h ∧
      (score φ D s c W).eval (x o) = directed (V o) s e)
    (fun _ _ _ he hp => ⟨hp.1, fun i => ⟨support_mono (hp.2 i).1 he, (hp.2 i).2⟩⟩)
    (fun _ _ _ _ _ he hp => ⟨support_mono hp.1 he, hp.2⟩)
    (measure_pair hn hF x φ V s c)
  rw [Fintype.card_coe] at hp
  exact hp

theorem choose_pair (hne : (pairs D s).Nonempty) :
    Read F x (work D s) (fun o _ => Realizes φ (x o) (V o))
      (fun o _ (e : pairs D s) => Winner (V o) s e.val.1 e.val.2) := by
  let : Nonempty ↥(pairs D s) := hne.to_subtype
  have hp := (measure_prices hn hF x φ V s).strengthen
    (start := fun o _ => Realizes φ (x o) (V o))
    (stop := fun o h c => Realizes φ (x o) (V o) ∧
      ∀ i : D.region s, PricePaid (x o) h (c i) ((V o).b i))
    (fun _ _ he => he) (fun _ _ _ _ ha _ hb => ⟨ha,hb⟩)
  apply hp.bind
  intro c
  apply (measure_pairs hn hF x φ V s c).bind
  intro W
  let p (e : pairs D s) := score φ D s c (W e)
  apply (greatest_under x (φ ∅) p (fun i j => compare_mem φ D s c hn hF (W i) (W j))).strengthen (fun _ _ h e => (h e).1)
  intro o h l j hs _ hj
  refine ⟨j.property, fun e he => ?_⟩
  rw [← (hs ⟨e,he⟩).2, ← (hs j).2]
  exact hj ⟨e,he⟩


end
end SFM.FiniteMenu.ForSlab
