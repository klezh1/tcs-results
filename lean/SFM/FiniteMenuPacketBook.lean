module

public import SFM.FiniteMenuPacket
public import SFM.InternalPriceInstallLookup

/-!
# Public calibration after a word of pilot choices

Each possible word specifies a public list of anchored instructions.
A single letter selects both the word and the corresponding calibration
phases. The calibration ledger is read only on the chosen branch and
remains usable after further queries or restriction to a smaller fiber.
-/

@[expose] public section
namespace SFM.FiniteMenu
open Finset SlabSlack Parameters Catalogue BaseField InternalPrice LiveProgress
open scoped Classical
noncomputable section

variable {n k : ℕ} {M : Global n} {Ω α ι X : Type} [DecidableEq α]
    {ν : Law Ω} {x : Ω → Addr n → ℝ} {off : Ω → ℝ}
    {A : ι → Finset α} {proj : Finset α → Addr n}

namespace Schedule.Fits

variable {a : List (Instruction α ι)} (u : Fits a M)

def packet (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hf : ∀ o ∈ ν.support, IsSubmodular (fun V => x o (proj V) - off o))
    {t : ℕ} (ht : 0 < t) (hl : a.length ≤ t) :
    Packet M ν (Fin M.letters) t where
  law := Batch.positive u.draw.law
  bad i o := alarm a A (u.draw.decode i) (fun V => x o (proj V) - off o)
  extent := (card_le_univ _).trans ((Fintype.card_fin _).le.trans
    (Nat.le_self_pow ht.ne' _))
  rate o ho := by
    rw [Batch.positive_mean]
    exact (u.bounded A proj (w := x o) (off := off o) ha (hf o ho)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (error_nn _))

end Schedule.Fits

namespace Packet

variable {s t : ℕ} (P : Packet M ν X s) {a : X → List (Instruction α ι)}
    (u : ∀ z, Schedule.Fits (a z) M)
    (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hf : ∀ o ∈ ν.support, IsSubmodular (fun V => x o (proj V) - off o))
    (ht : 0 < t) (hl : ∀ z, (a z).length ≤ t)

def calibrated := P.attach fun z => (u z).packet ha hf ht (hl z)

abbrev Code (X : Type) (M : Global n) := Σ _ : X, Fin M.letters

theorem calibrated_good {z : Code X M} {o : Ω}
    (h : ¬(P.calibrated u ha hf ht hl).bad z o) :
    ¬ P.bad z.1 o ∧ ¬ Schedule.alarm (a z.1) A ((u z.1).draw.decode z.2)
      (fun V => x o (proj V) - off o) :=
  not_or.mp h

variable (A proj) (fixed : X → List (Addr n))

def reads (z : Code X M) := fixed z.1 ++ (u z.1).reads A proj z.2

theorem count (z : Code X M) :
    (reads A proj u fixed z).length = (fixed z.1).length + Schedule.cost (a z.1) n := by
  rw [reads,List.length_append,Schedule.Fits.size]

variable {A proj}

theorem lookup (z : Code X M) {l : List (Addr n)} {κ : Law Ω}
    (hp : reads A proj u fixed z ⊆ l) (r : Reply κ x M.target l)
    (hs : ∀ o ∈ κ.support, ¬ (P.calibrated u ha hf ht hl).bad z o) :
    fixed z.1 ⊆ l ∧ (∀ o ∈ κ.support, ¬P.bad z.1 o) ∧
    ∃ T : Install.Lookup A proj (a z.1) l,
      ∀ o ∈ κ.support, ∀ I : Instruction α ι, I.anchor ∈ a z.1 →
        I.cost A (fun V => x o (proj V) - off o) (T.phase I) ≤
          I.target A (fun V => x o (proj V) - off o) := by
  have h₁ : (u z.1).reads A proj z.2 ⊆ l := fun _ he =>
    hp (List.mem_append.mpr (Or.inr he))
  obtain ⟨T,hT⟩ := Install.lookup A proj (u z.1) z.2 h₁ r
  have he := fun o ho => P.calibrated_good u ha hf ht hl (hs o ho)
  exact ⟨fun _ hv => hp (List.mem_append.mpr (Or.inl hv)),fun o ho => (he o ho).1,
    T,fun o ho => hT o ho (off o) (he o ho).2⟩

end Packet
end
end SFM.FiniteMenu
