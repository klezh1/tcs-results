module

public import SFM.RepairBinCarrier
public import SFM.MeasuredSampleBinRefresh

/-!
# The cached bin is admissible at the new live history

An equality of public names and agreement on the interior classes
give an actual identity of the local carrier sizes. No bijection
or equality of the ambient live universes is required.
-/

@[expose] public section
namespace SFM.Repair.Front

open Finset Phases Phases.Scores MeasuredSample Mesh
open scoped Classical
noncomputable section

variable {α Ω Ψ Z γ δ β : Type} [Fintype α] [Fintype Ω] [Fintype Ψ] [Fintype Z]
    [DecidableEq α] [DecidableEq Ω] [DecidableEq Ψ] [DecidableEq β] [LinearOrder γ]
    {c : Front α Ω Z} {d : Front α Ψ Z}
    {proj : Finset α → Finset β}
    (hpj : ∀ f, IsSubmodular f → IsSubmodular (f ∘ proj))
    (p : α ↪ γ) (ρ : ℕ → ℝ) (w : ℝ) (target : ∀ m, Option (Fin m) ↪ δ)
    {θ η : ℝ} {b b' : ℕ}

def name (c : Front α Ω Z) (θ : ℝ) (b : ℕ) :=
  Bins.name c.birth θ (b + c.birth.shift .bin θ)

def bin (c : Front α Ω Z) (θ : ℝ) (b : ℕ)
    (hpj : ∀ f, IsSubmodular f → IsSubmodular (f ∘ proj))
    (p : α ↪ γ) (ρ : ℕ → ℝ) (w : ℝ) (target : ∀ m, Option (Fin m) ↪ δ) :=
  Bin.ofScores c.active θ b (c.labels θ b) (proj ∘ c.birth.lift c.T c.o)
    (fun f hf => c.birth.lift_submodular c.T c.o (hpj f hf))
    (((c.labels θ b).trans c.u).trans p) (target _)
    (Bin.restrictRep (c.labels θ b)
      (Bin.labels (c.u.trans p) (ρ ∘ c.active.pos) w c.active θ))

omit [DecidableEq α] [DecidableEq Ω] in
theorem atoms_eq (hc : c.Interior θ b) (a : α) :
    a ∈ c.atoms θ b ↔ inside ((c.name θ b).2 a) ∧ c.g a = a := by
  have he := (c.chart hc).members a
  rw [c.wire_chart] at he
  exact (show a ∈ c.atoms θ b ↔ ∃ i, enumerate (c.atoms θ b) i = a from
    ⟨enumerate_all _ _,fun ⟨i,h⟩ => h ▸ enumerate_mem _ i⟩).trans he

omit [DecidableEq α] [DecidableEq Ω] [DecidableEq Ψ] in
theorem same_atoms (hc : c.Interior θ b) (hd : d.Interior η b')
    (hn : c.name θ b = d.name η b')
    (hg : ∀ a, inside ((c.name θ b).2 a) → c.g a = d.g a) :
    c.atoms θ b = d.atoms η b' := by
  ext a
  rw [atoms_eq hc, atoms_eq hd, ← hn]
  exact and_congr_right fun h => by rw [hg a h]

private theorem match_charts {A B : Finset α}
    {x : Chart α Ω (Fin A.card) Z} {y : Chart α Ψ (Fin B.card) Z}
    (hx : x.wire = enumerate A) (hy : y.wire = enumerate B)
    (he : A = B) (hs : x.snapshot = y.snapshot)
    (hg : ∀ a, inside (x.snapshot a) → x.g a = y.g a) :
    Bin.Refresh.Unchanged (x.model hpj p ρ w (target _)) (y.model hpj p ρ w (target _)) := by
  subst B
  have h : x.Same y := ⟨hs,hx.trans hy.symm,hg⟩
  exact .same (h.transfer hpj p ρ w (target _))

theorem unchanged (hc : c.Interior θ b) (hd : d.Interior η b')
    (hn : c.name θ b = d.name η b')
    (hg : ∀ a, inside ((c.name θ b).2 a) → c.g a = d.g a) :
    Bin.Refresh.Unchanged (c.bin θ b hpj p ρ w target) (d.bin η b' hpj p ρ w target) :=
  match_charts hpj p ρ w target (A := c.atoms θ b) (B := d.atoms η b')
    (x := c.chart hc) (y := d.chart hd) (c.wire_chart hc) (d.wire_chart hd)
    (same_atoms hc hd hn hg) (congrArg Prod.snd hn) hg

end
end SFM.Repair.Front
