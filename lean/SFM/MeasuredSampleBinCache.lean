module

public import SFM.MeasuredSampleBinRefresh
public import SFM.RepairBinCatalogue

/-!
# One catalogue for all phases and transfer to a current phase

The catalogue index type may consist only of realized interior
snapshots. No local chart is required at an unused name. On a change,
each clean bin picks a compatible catalogue entry and transfers the
supported records. All remaining bins are freshly installed.
-/

@[expose] public section
namespace SFM.MeasuredSample.Mesh.Bin.Cache

open Finset PriceTransport Refresh
open scoped Classical
noncomputable section

variable {α β δ I : Type} [Fintype α] [DecidableEq α] [LinearOrder β] [LinearOrder δ]
    [Fintype I] {σ : I → Type} [∀ i, Fintype (σ i)] [∀ i, DecidableEq (σ i)]
    {h l : History α} {n L R k J P d : ℕ} {C : ℝ}

abbrev Book (σ : I → Type) := ∀ i, Records (σ i)

def Stored (p : ∀ i, Bin α (σ i) β δ) (L R k : ℕ) (h : History α) (a : Book σ) :=
  ∀ i, (p i).Stocked L R k h (a i)

def Correct (p : ∀ i, Bin α (σ i) β δ) (L : ℕ) (f : Table α) (a : Book σ) :=
  ∀ i, (p i).Correct f (a i) L

variable {p : ∀ i, Bin α (σ i) β δ} {a : Book σ}

omit [LinearOrder δ] [Fintype I] in
theorem Stored.mono (ha : Stored p L R k h a) (hl : h ⊆ l) :
    Stored p L R k l a := fun i => (ha i).mono hl

theorem install (u : ∀ i, Rate (σ i) n L J C)
    (hc : ∀ i, (occupied (p i).key).card ≤ P) (hR : 16 ≤ R) (hk : (L : ℝ)*C ≤ k) :
    ∃ v, Timed h (Fintype.card I * maxSetup L R k P)
      (Fintype.card I * maxSetupBits n L R k P) (Ticket (Stored p L R k)) v ∧
      ∀ f, IsSubmodular f → v f (miss (Correct p L f)) ≤
        Fintype.card I * (P * (n : ℝ)^(-C)) := by
  have hx (i) :
      ∃ v, Timed h (maxSetup L R k P) (maxSetupBits n L R k P)
        (Ticket ((p i).Stocked L R k)) v ∧
        ∀ f, IsSubmodular f → v f (miss (fun a => (p i).Correct f a L)) ≤
          P * (n : ℝ)^(-C) := by
    obtain ⟨v,ht,ha⟩ := (p i).install (h := h) (u i) hR hk
    exact ⟨v,ht.mono ((p i).setup_le (u i) R k (hc i))
        ((p i).setupBits_le (u i) R k (hc i)),
      fun f hf => (ha f hf).trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (hc i)) (by positivity))⟩
  have ht := Ticket.collect univ (Y := fun i => Records (σ i)) (fun i _ => emptyRecord (σ i))
    (q := fun _ => maxSetup L R k P) (b := fun _ => maxSetupBits n L R k P)
    (E := fun i => (p i).Stocked L R k) (P := fun i f y => (p i).Correct f y L)
    (ε := fun _ => P * (n : ℝ)^(-C)) (fun i _ => hx i)
  have he : Ticket.collected univ (fun i _ => emptyRecord (σ i))
      (fun i => (p i).Stocked L R k) = Stored p L R k := by
    funext t y
    simp [Ticket.collected, Stored]
  simp only [sum_const,smul_eq_mul,nsmul_eq_mul,card_univ,he] at ht
  obtain ⟨v,hv,hv'⟩ := ht
  refine ⟨v,hv, fun f hf => ?_⟩
  have ht : Ticket.correct univ (fun i f y => (p i).Correct f y L) f = Correct p L f := by
    funext y
    simp [Ticket.correct,Correct]
  rw [← ht]
  exact hv' f hf

variable {τ : ℕ → Type} [∀ b, Fintype (τ b)] [∀ b, DecidableEq (τ b)]
    {S D : Finset ℕ} {q : ∀ b, Bin α (τ b) β δ}

omit [Fintype I] in
theorem Stored.clean (ha : Stored p L R k h a)
    (hm : ∀ b ∈ S, b ∉ D → ∃ i, Unchanged (p i) (q b)) :
    Clean S D q L R k h (fun f => Correct p L f a) := by
  intro b hb hd
  obtain ⟨i,hi⟩ := hm b hb hd
  exact hi.use (ha i) (fun _ hg => hg i)

omit [Fintype I] in
theorem Stored.refresh (ha : Stored p L R k h a)
    (u : ∀ b ∈ S, Rate (τ b) n L J C)
    (hc : ∀ b ∈ S, (occupied (q b).key).card ≤ P)
    (hR : 16 ≤ R) (hk : (L : ℝ) * C ≤ k)
    (hm : ∀ b ∈ S, b ∉ D → ∃ i, Unchanged (p i) (q b)) (hd : D.card ≤ d) :
    ∃ v, Timed h (d * maxSetup L R k P) (d * maxSetupBits n L R k P)
      (Ticket (Bundle.Stored S q L R k)) v ∧
      ∀ f, IsSubmodular f →
        v f (miss (fun y => Correct p L f a → Bundle.Correct S q L f y)) ≤
          d * (P * (n : ℝ)^(-C)) :=
  patch u hc hR hk ((card_le_card inter_subset_right).trans hd) (ha.clean hm)

end
end SFM.MeasuredSample.Mesh.Bin.Cache
