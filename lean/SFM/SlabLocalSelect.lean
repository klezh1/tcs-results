module

public import SFM.FiniteMenuSlab
public import SFM.FiniteMenuBind
public import SFM.FiniteMenuMass

/-!
# A measured choice of a slab followed by its winning pair

The random draw has no query steps, so its continuation starts with
exactly the paid history at launch. The continuation inspects the
selected slab alone. Its allowance is uniform in that slab.
-/

@[expose] public section
namespace SFM.SlabLocal
open Finset Kernels Transfer Slab FiniteMenu FiniteMenu.Simulation MeasuredSample
open scoped Classical
noncomputable section

variable {Q α ι σ β Ω : Type} [Fintype α] [Fintype ι] [Fintype σ]
  [DecidableEq α] [DecidableEq ι] [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β}

namespace Choice

def fromPair (z : σ) (e : pairs D z) : Choice D :=
  ⟨z,e.val.1,e.val.2,e.property⟩

noncomputable instance : Fintype (Choice D) :=
  Fintype.ofSurjective (fun a : Σ z, ↥(pairs D z) => fromPair a.fst a.snd) (by
    rintro ⟨z,i,j,he⟩
    exact ⟨⟨z,⟨(i,j),he⟩⟩,rfl⟩)

def wins (v : Visit D r) (c : Choice D) := Winner v c.slab c.i c.j

theorem nonempty (v : Visit D r) (hc : ∀ z, Calibrated v z) (hp : 0 < total v) :
    Nonempty (Choice D) := by
  have he : ∃ z, 0 < v.L z := by
    by_contra! h
    exact hp.not_ge (sum_nonpos fun z _ => h z)
  obtain ⟨z,hz⟩ := he
  obtain ⟨i,j,hi⟩ := exists_winner v z (hc z) hz
  exact ⟨⟨z,i,j,hi.1⟩⟩

end Choice

section
variable {I J Y Z : Type} {M : Menu Q I J} {l : List Q} {q b : ℕ}

def followDraw : {b : ℕ} → Tree M Z l 0 b →
    (Z → Tree M Y l q 0) → Tree M Y l q b
  | b, .output z, k => MeasuredSample.widen (k z) le_rfl (Nat.zero_le b)
  | _+1, .signal s t, k => .signal s fun u => followDraw (t u) k

theorem payoff_followDraw [Fintype Q] (x : Q → ℝ) (g : Y → ℝ)
    (p : Tree M Z l 0 b) (k : Z → Tree M Y l q 0) :
    payoff M x g (followDraw p k) = payoff M x (fun z => payoff M x g (k z)) p := by
  induction b with
  | zero =>
    cases p with
    | output z => rw [followDraw,payoff_widen,payoff]
  | succ b ih =>
    cases p with
    | output z => rw [followDraw,payoff_widen,payoff]
    | signal s t =>
      rw [followDraw,payoff,payoff]
      exact congrArg (mix _) (funext fun u => ih (t u))

end

variable [Fintype Q] {s : Budget.Scale} {n : ℕ} {F : Finset (Form Q)}
  (hn : Fintype.card α ≤ n) (hF : ForSlab.list Q n ⊆ F)
  (hs : 1024 ≤ s.p 1) (hm : ∀ z, ((D.region z).card : ℝ) ≤ 2*s.p 32000)
  (x : Ω → Q → ℝ) (φ : Finset α → Q) (V : Ω → Visit D r) (dummy : Choice D)

omit [Fintype σ] in
include hn hF hs hm dummy in
theorem read_choice (z : σ) :
    Read F x (allowance s)
      (fun o _ => Realizes φ (x o) (V o) ∧ Calibrated (V o) z ∧ 0 < (V o).L z)
      (fun o _ (c : Choice D) => c.slab = z ∧ c.wins (V o)) := by
  by_cases hz : (pairs D z).Nonempty
  · have H := (ForSlab.choose_pair hn hF x φ V z hz).more (work_le s D z hs (hm z))
    apply (H.map (Choice.fromPair z) (last := fun o _ (c : Choice D) =>
      c.slab = z ∧ c.wins (V o)) (fun _ _ _ hp => ⟨rfl,hp⟩)).strengthen
    · exact fun _ _ e => e.1
    · exact fun _ _ _ _ _ _ e => e
  · apply Read.output dummy
    intro o l h
    obtain ⟨i,j,he⟩ := exists_winner (V o) z h.2.1 h.2.2
    exact (hz ⟨(i,j),he.1⟩).elim

include hn hF hs hm dummy in
/-- Every positive branch carries its actual maximizing pair. A common
positive scaling of the paid forms, possibly different for every input,
cancels out of the proportional choice. -/
theorem measured_choice {l : List Q} (W : σ → Form Q)
    (hw : masses W ⊆ F) (hl : ∀ z, (W z).Supported l) :
    ∃ p : Tree (menu F) (Choice D) l (allowance s) (Fintype.card σ),
    ∀ o, Realizes φ (x o) (V o) → (∀ z, Calibrated (V o) z) → 0 < total (V o) →
    ∀ a : ℝ, 0 < a → (∀ z, (W z).eval (x o) = a*(V o).L z) →
    ∃ c : σ → Choice D, (∀ z, 0 < (V o).L z →
        (c z).slab = z ∧ (c z).wins (V o)) ∧
      ∀ g : Choice D → ℝ, payoff (menu F) (x o) g p =
        ∑ z, chance (V o) z * g (c z) := by
  have hp := read_choice hn hF hs hm x φ V dummy
  unfold Read at hp
  choose t ht using hp
  let k : Option σ → Tree (menu F) (Choice D) l (allowance s) 0 :=
    fun z => z.elim (.output dummy) (fun u => asPolicy l (t u))
  refine ⟨followDraw (sample W F hw hl) k,fun o ho hc hv a ha he => ?_⟩
  let c (z : σ) := run (observe F) (x o) l (t z)
  refine ⟨c,?_,?_⟩
  · intro z hz
    have hh := ht z o l ⟨ho,hc z,hz⟩
    dsimp only at hh
    rw [SignOracle.finish_run] at hh
    exact hh
  · intro g
    have hn' (z : σ) : 0 ≤ (W z).eval (x o) :=
      (he z).symm ▸ mul_nonneg ha.le ((V o).width_nonneg z)
    have ht' : ∑ z, (W z).eval (x o) = a * total (V o) := by
      simp only [he,total,mul_sum]
    rw [payoff_followDraw,sample_payoff W F hw hl _ hn',ht',ite_eq_left (mul_pos ha hv),
      Finset.sum_div]
    refine sum_congr rfl fun z _ => ?_
    change (W z).eval (x o) * payoff (menu F) (x o) g (asPolicy l (t z)) /
      (a*total (V o)) = _
    rw [payoff_asPolicy,he,← div_mul_eq_mul_div,mul_div_mul_left _ _ ha.ne']
    rfl

end
end SFM.SlabLocal
