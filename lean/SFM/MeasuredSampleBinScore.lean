module

public import SFM.MeasuredSampleBinUniform
public import SFM.RepairJournal

/-!
# The bin construction on the score lattice

The concrete address map places every higher bin before the chosen
one. Restrict the journal on score ties and bin endpoints to the
carrier of this bin. The opposing signed scores imply a bound on the
number of observed counts independent of the number of thresholds.
-/

@[expose] public section
namespace SFM.MeasuredSample.Mesh.Bin

open Finset Repair Repair.Phases Repair.Phases.Scores
open scoped Classical
noncomputable section

variable {α Ω ι β δ Z : Type} [DecidableEq α] [Fintype Ω] [DecidableEq Ω]
    [Fintype ι] [DecidableEq ι] [Fintype Z] [LinearOrder β]
    (s : Scores Ω (Signs Z)) (θ : ℝ) (b : ℕ) (e : ι ↪ Ω)
    (proj : Finset Ω → Finset α)
    (hpj : ∀ f, IsSubmodular f → IsSubmodular (f ∘ proj))
    (priority : ι ↪ β) (target : Option ι ↪ δ) (rep : ι → Option ι)

def ofScores : Bin α ι (ℕᵒᵈ ×ₗ (ℕᵒᵈ ×ₗ β)) δ where
  table := s.binTable θ b e proj
  locate U := proj (Repair.earlier (s.raw .bin θ) b ∪ U.map e)
  price f U := by simp [binTable]
  sub f hf := s.binTable_submodular θ b e (hpj f hf)
  source := s.source θ e priority
  target := target
  rep := rep
  key := s.restrictCount θ e

variable {s θ b e proj}

omit [DecidableEq ι] in
theorem scores_occupied (hb : s.InBin θ e b) (hs : s.Balanced) (hl : 0 ≤ θ) (hu : θ ≤ 1) :
    (Mesh.occupied (s.restrictCount θ e)).card ≤ Fintype.card Z * 8 + 1 := by
  let k := s.restrictCount θ e
  let T := Mesh.occupied k
  have hd (i j : ι) : k i ≤ k j + Fintype.card Z * 8 := by
    have he : s.location .bin (residue s.K θ) (e i) =
        s.location .bin (residue s.K θ) (e j) := by
      rw [location_eq hs hl hu, location_eq hs hl hu, hb.mem, hb.mem]
    have ht := hs.total_le he
    rw [total_eq hs hl hu, total_eq hs hl hu] at ht
    unfold k restrictCount
    dsimp only [Function.comp_apply]
    omega
  rcases T.eq_empty_or_nonempty with h₀ | h₀
  · change T.card ≤ _
    simp [h₀]
  let m := T.min' h₀
  have hm : m ∈ T := T.min'_mem h₀
  obtain ⟨j,_,he⟩ := mem_image.mp hm
  have hw : T ⊆ Icc m (m + Fintype.card Z * 8) := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_Icc.mpr ⟨T.min'_le _ hx, (hd i j).trans_eq
      (congrArg (· + Fintype.card Z * 8) he)⟩
  refine (card_le_card hw).trans ?_
  rw [Nat.card_Icc]
  omega

variable [Fintype α] {h : History α}

theorem scores_journal (hb : s.InBin θ e b) (hp : Monotone s.plain)
    (hc : s.Covers proj θ h.toFinset) (i₀ : ι) :
    (ofScores s θ b e proj hpj priority target rep).Journal h (s.pos ∘ e) :=
  hb.source_journal hp hc i₀ priority

end
end SFM.MeasuredSample.Mesh.Bin
