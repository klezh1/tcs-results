module

public import SFM.FiniteMenuSlot
public import SFM.RestrictionAudit

/-!
# Local equivalence of rows

A birth coordinate either retains its two scores or stays beyond the
same end of the enlarged interval. A pinned endpoint outside the row
is interchangeable with an ordinary coordinate on that side.
-/

@[expose] public section
namespace SFM.Sparse.Parity.Local
open Finset RestrictionAudit Folds Widths
open scoped Classical
noncomputable section

abbrev Value := Bool ⊕ ℝ × ℝ

def low (a c : ℝ) : Value → Prop
  | .inl p => p = false
  | .inr v => v.1 + c ≤ a

def high (b c : ℝ) : Value → Prop
  | .inl p => p = true
  | .inr v => b ≤ v.1 - c

def test (d : Bool) (t : ℝ) : Value → Prop
  | .inl p => p = true
  | .inr v => if d then t ≤ v.1 + v.2 else t < v.1 - v.2

def valid (c : ℝ) : Value → Prop
  | .inl _ => True
  | .inr v => |v.2| ≤ c

def same (a b c : ℝ) (u v : Value) :=
  u = v ∨ low a c u ∧ low a c v ∨ high b c u ∧ high b c v

variable {a b c t : ℝ} {u v : Value} {d : Bool}

theorem same.symm (h : same a b c u v) : same a b c v u :=
  h.imp Eq.symm fun h => h.imp And.symm And.symm

theorem low_test (ht : if d then a < t else a ≤ t)
    (h : low a c u) (hv : valid c u) : ¬test d t u := by
  rcases u with p | ⟨x,y⟩
  · exact fun e => Bool.false_ne_true ((show p = false from h).symm.trans e)
  change x+c ≤ a at h
  obtain ⟨hn,hp⟩ := abs_le.mp (show |y| ≤ c from hv)
  cases d <;> simp only [Bool.false_eq_true,↓reduceIte,test] at ht ⊢ <;> linarith

theorem high_test (ht : if d then t ≤ b else t < b)
    (h : high b c u) (hv : valid c u) : test d t u := by
  rcases u with p | ⟨x,y⟩
  · exact h
  change b ≤ x-c at h
  obtain ⟨hn,hp⟩ := abs_le.mp (show |y| ≤ c from hv)
  cases d <;> simp only [Bool.false_eq_true,↓reduceIte,test] at ht ⊢ <;> linarith

theorem same.test_iff (h : same a b c u v) (hu : valid c u) (hv : valid c v)
    (hl : if d then a < t else a ≤ t) (hr : if d then t ≤ b else t < b) :
    test d t u ↔ test d t v := by
  rcases h with rfl | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · rfl
  · exact iff_of_false (low_test hl h₁ hu) (low_test hl h₂ hv)
  · exact iff_of_true (high_test hr h₁ hu) (high_test hr h₂ hv)

variable {β ι κ : Type} (f : Labels β ι) (q φ : ι → ℝ)
  (g : Labels β κ) (r ψ : κ → ℝ)

def record (i : β) : Value := Sum.map id (fun j => (q j,φ j)) (f i)

def full := ∀ i : ι, ∃ a, f a = .inr i

theorem recorded {i : β} {j : ι} (hi : f i = .inr j) :
    record f q φ i = .inr (q j,φ j) := by simp only [record,hi,Sum.map_inr]

theorem record_valid (hb : ∀ j, |φ j| ≤ c) (i : β) : valid c (record f q φ i) := by
  unfold record
  cases f i
  · trivial
  · exact hb _

def Agrees (a b c : ℝ) :=
  ∀ i, same a b c (record f q φ i) (record g r ψ i)

variable {f g q φ r ψ}

theorem Agrees.symm (h : Agrees f q φ g r ψ a b c) : Agrees g r ψ f q φ a b c :=
  fun i => (h i).symm

theorem Agrees.cover (h : Agrees f q φ g r ψ a b c) (hf : full f) (i : ι) :
    (∃ j, q i = r j ∧ φ i = ψ j) ∨ q i+c ≤ a ∨ b ≤ q i-c := by
  obtain ⟨x,hx⟩ := hf i
  have he := h x
  rw [recorded _ _ _ hx] at he
  rcases he with he | ⟨hl,_⟩ | ⟨hr,_⟩
  · left
    unfold record at he
    cases hg : g x with
    | inl z => rw [hg] at he; contradiction
    | inr j =>
      rw [hg,Sum.map_inr] at he
      exact ⟨j,Prod.mk.inj (Sum.inr.inj he)⟩
  · exact Or.inr (Or.inl hl)
  · exact Or.inr (Or.inr hr)

theorem Agrees.grid (h : Agrees f q φ g r ψ a b c) (hf : full f) (hg : full g)
    (hb : ∀ i, |φ i| ≤ c) (hb' : ∀ i, |ψ i| ≤ c) (T : Finset ℝ) (δ : ℝ) :
    Window T q φ c δ a b = Window T r ψ c δ a b := by
  funext S
  exact propext ⟨fun hS => move hS hb' (h.symm.cover hg),
    fun hS => move hS hb (h.cover hf)⟩

theorem Agrees.relevant {m : ℕ} {R : ℝ} {p : Fin 2} {j : Rows m}
    (h : Agrees f q φ g r ψ (lo R p j) (hi R p j) (R/4)) (hf : full f)
    (ha : relevant q φ R p j) : relevant r ψ R p j := by
  obtain ⟨i,hφ,h₁,h₂⟩ := ha
  rcases h.cover hf i with ⟨z,he,hz⟩ | h | h
  · exact ⟨z,hz ▸ hφ,he ▸ h₁,he ▸ h₂⟩
  · linarith
  · linarith

end
end SFM.Sparse.Parity.Local
