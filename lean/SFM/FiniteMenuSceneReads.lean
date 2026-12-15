module

public import SFM.FiniteMenuScene

/-!
# Reading a sort invoice and the two mask intersections

The fixed part of each scene uses at most two addresses per run and
four further corners. The random part may come from a larger pooled
list of anchored instructions.
-/

@[expose] public section
namespace SFM.BaseField.Scene.Design
open Finset Kernels FiniteMenu FiniteMenu.Catalogue InternalPrice.PilotRoute
open scoped Classical
noncomputable section

variable {α ι B Z : Type} [DecidableEq α] [Fintype B] [DecidableEq B] [Fintype Z]
    {n : ℕ} {R : Scene α ι B Z} (P : Finset α) {l : List ι}
    (T : R.Design l) (proj : Finset α → Addr n) {G : Global n}
    {d N : ℕ} {o : ℝ} {pool : List (Instruction α ι)}

theorem read (ho : R.Ordered l)
    (hv : Runs.Small d N (fun i => R.q (R.label i) - o) l)
    (hm : R.positions l * (R.keys.length+1) ≤ G.bound)
    (hd : 2^d ≤ G.bound) (hn : N ≤ G.bound)
    (hf : Listed G.numbers (2*R.h))
    (u : Schedule.Fits pool G) (hs : T.acts.Sublist pool) :
    ∃ reads : List (Addr n),
      reads.length ≤ 2*(R.positions l * (R.keys.length+1)) + 4 ∧
      ∀ (h : List (Addr n)), reads ⊆ h →
        ∀ t : Instruction α ι → ℝ, (∀ J ∈ pool, J.physical R.atom proj (t J) ⊆ h) →
          Nonempty (T.Measured P proj G h t) := by
  obtain ⟨I,he⟩ := invoice P ho hv
  refine ⟨I.reads proj ++ (R.corners P l proj).toList, ?_, ?_⟩
  · rw [List.length_append,Invoice.read_count,length_toList]
    exact Nat.add_le_add_left (Repair.four_card _ _ _) _
  intro h hh t ht
  have hc : Schedule.cost T.acts n ≤ G.bound := by
    refine le_trans ?_ u.charge
    unfold Schedule.cost
    exact (hs.map _).sum_le_sum (fun _ _ => Nat.zero_le _)
  apply T.measured proj I he hm hd hn u.sized hf hc (fun J hJ => u.heights J (hs.subset hJ))
    t (fun J hJ => ht J (hs.subset hJ))
  · exact fun _ hx => List.mem_toFinset.mpr (hh
      (List.mem_append_right _ (mem_toList.mpr hx)))
  · exact fun _ hx => hh (List.mem_append_left _ hx)

end
end SFM.BaseField.Scene.Design
