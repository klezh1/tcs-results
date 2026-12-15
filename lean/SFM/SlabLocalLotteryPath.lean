module

public import SFM.FiniteMenuLottery
public import SFM.RepairBatch
public import SFM.RelativeGainGuard

/-!
# Public lottery followed by a fixed-size batch

The draw selects a list of physical addresses. One final virtual test
uses the last sign reply, which is still the incoming reply if the list
is empty. The only random public instruction is the initial draw.
-/

@[expose] public section
namespace SFM.SlabLocal.Lottery
open Finset Prior InformationCost
open scoped Classical
noncomputable section

variable {X : Type*} {μ : SlabSlack.Law X} {K : ℕ}
    {Ω Code Q A R Y ι : Type} {S : List Q → Type}
    (P : Kernels.Problem Ω Code Q A R Y S) (x : ι → Ω)
    (L : FiniteMenu.Lottery μ K) (ask : X → List Q)
    (r : R) (y : Y) (check : Fin K → R → ι → Prop)

abbrev Local (K : ℕ) (Q R : Type) := Option (Fin K × List Q × R)

variable (S) in
def machine : Machine ι Q R Y (Fin K) (Local K Q R) S where
  act
    | none, _ => .draw L.law
    | some (i,[],v), _ => .check (fun j => decide (check i v j))
    | some (_,a :: _,_), _ => .ask a
  update
    | none, .inr (.inr i) => some (i,ask (L.decode i),r)
    | some (i,_ :: l,_), .inl v => some (i,l,v)
    | z, _ => z
  answer _ := y

local notation "m₀" => (machine S L ask r y check)

theorem path (i : Fin K) (j : ι) (g h : List Q)
    (l : List (Letter R (Fin K))) (hl : l.length = g.length + 1)
    (hp : 0 < (m₀).likelihood P x (some (i,g,PolicyTrace.reply P (x j) h)) h j l) :
    let z : Local K Q R := some (i,g,PolicyTrace.reply P (x j) h)
    let v := PolicyTrace.reply P (x j) (Repair.post g h)
    (m₀).finish z h l = (some (i,[],v),Repair.post g h) ∧
      ((m₀).passes z h l ↔ check i v j) ∧ (m₀).calls z h l = g.length := by
  induction g generalizing h l with
  | nil =>
    rcases l with _ | ⟨e,l⟩
    · simp at hl
    have he : l = [] := List.length_eq_zero_iff.mp (by simpa using hl)
    subst l
    let v := PolicyTrace.reply P (x j) h
    rcases e with w | b | a
    · simp [Machine.likelihood,machine,Action.prob] at hp
    · have he : decide (check i v j) = b := by
        by_contra hn
        simp [Machine.likelihood,machine,Action.prob] at hp
        rw [ite_eq_right hn] at hp
        exact lt_irrefl (0:ℝ) hp
      subst b
      refine ⟨rfl,?_,rfl⟩
      change (decide (check i v j) = true ∧ True) ↔ check i v j
      simp
    · simp [Machine.likelihood,machine,Action.prob] at hp
  | cons a g ih =>
    rcases l with _ | ⟨e,l⟩
    · simp at hl
    let z : Local K Q R := some (i,a :: g,PolicyTrace.reply P (x j) h)
    rw [Machine.likelihood] at hp
    have h₁ := pos_of_mul_pos_left hp ((m₀).likelihood_nonneg _ _ _ _ _ _)
    have h₂ := pos_of_mul_pos_right hp (((m₀).act z h).nonneg P x j e)
    have he : e = .inl (PolicyTrace.reply P (x j) (a :: h)) := by
      rcases e with w | b | d
      · change 0 < (if PolicyTrace.reply P (x j) (a :: h) = w then (1:ℝ) else 0) at h₁
        split at h₁
        · next hv => rw [hv]
        · exact False.elim (lt_irrefl _ h₁)
      · exact False.elim (lt_irrefl (0:ℝ) h₁)
      · exact False.elim (lt_irrefl (0:ℝ) h₁)
    subst e
    obtain ⟨hf,hk,hc⟩ := ih (a :: h) l (by simpa using hl) h₂
    refine ⟨hf,?_,?_⟩
    · exact ⟨fun ok => hk.mp ok.2,fun ok => ⟨rfl,hk.mpr ok⟩⟩
    · exact (congrArg (1 + ·) hc).trans (Nat.add_comm 1 g.length)

end
end SFM.SlabLocal.Lottery
