module
public import SFM.FilterPrimaryQuality
public import SFM.FilterMeshField
public import SFM.FiniteMenuPrimaryControl

/-!
# One public pilot word at an occupied primary cell

The lottery and inspection rules are common to the whole retained
support. Positivity is tested on the full table, and no score or
width of a hidden minor is read by the controller.
-/

@[expose] public section
namespace SFM.FilterMesh.Cell
open Finset Kernels Folds Widths BaseField BaseField.Windows
open FiniteMenu LiveProgress FilterPilot
noncomputable section

variable {n d N r K : ℕ} {v : Direction N d} {j : ℤ} {Ω ι : Type}
  [Fintype ι] [DecidableEq ι] {ν : SlabSlack.Law Ω}
  {f : Ω → Finset (Fin n) → ℝ} {l : List (Finset (Fin n))}
  {M : Global n} (C : Cell v j) (q φ : ι → ℝ) (proj : Finset ι → Finset (Fin n))

theorem interval (v : Direction N d) (j : ℤ) : lo (width v) j < hi (width v) j :=
  sub_pos.mp ((difference v j).symm ▸ width_pos v)

abbrev Setup (C : Cell v j) (q φ : ι → ℝ) (proj : Finset ι → Finset (Fin n))
    (M : Global n) (l : List (Finset (Fin n))) :=
  Trial.Setup (joint (thresholdLaw C.left C.right (interval v j)) (shifts (phases_pos d)))
    (Repair.meshTotal q φ proj (lo (width v) j) (step d) (count v))
    (fun z => Trial.doubled q φ proj (count v) z.1)
    M.target M.aggregate M.numbers (d+3) l

abbrev law {F : Finset ι → ℝ} (hf : IsSubmodular F)
    (hp : 0 < fee q φ v j F) :=
  BaseField.primary hf q φ C.left C.right (interval v j) (phases_pos d) hp

private theorem launch_at (right : ℝ) (he : right = tick (lo (width v) j) (step d) (count v))
    (hu : right ∈ points d) (hlt : lo (width v) j < right)
    (hb : count v ≤ M.bound) (hd : d+3 ≤ M.bound)
    (paid : Repair.primary q φ proj ⊆ l.toFinset)
    (hk : (count v * phases d)^r ≤ K) :
    ∃ S : Trial.Setup (joint (thresholdLaw C.left hu hlt) (shifts (phases_pos d)))
        (Repair.meshTotal q φ proj (lo (width v) j) (step d) (count v))
        (fun z => Trial.doubled q φ proj (count v) z.1) M.target M.aggregate M.numbers (d+3) l,
    ∃ launch : Menu.Signs M.I → Bool × PublicDraw (Fin r → ℝ × Fin (phases d)) K,
    ∀ (w : Finset (Fin n) → ℝ) (off : ℝ) (hf : IsSubmodular (fun A => w (proj A) - off)),
      let b := sweep (points d) (lo (width v) j) right (profile (fun A => w (proj A) - off) q φ)
      let out := launch (observe M.target w l)
      (out.1 = true ↔ 0 < b) ∧ ∀ hp : 0 < b,
        S.Ready out.2 (BaseField.primary hf q φ C.left hu hlt (phases_pos d) hp) w := by
  subst right
  exact ⟨M.primary_setup q φ proj C.left hu hlt (phases_pos d) hb hd paid,
    M.primary_control q φ proj C.slice C.left hu hlt (phases_pos d) hb hd (exponent v) paid hk⟩

theorem controller (hb : count v ≤ M.bound) (hd : d+3 ≤ M.bound)
    (paid : Repair.primary q φ proj ⊆ l.toFinset) (hk : (count v * phases d)^r ≤ K)
    (reply : Reply ν f M.target l) (F : Ω → Finset ι → ℝ)
    (hf : ∀ o ∈ ν.support, IsSubmodular (F o))
    (he : ∀ o ∈ ν.support, ∃ c, F o = fun a => f o (proj a) - c) :
    ∃ S : C.Setup q φ proj M l, ∃ D : PublicDraw (Fin r → ℝ × Fin (phases d)) K,
      ∀ o, ∀ ho : o ∈ ν.support, ∀ hp : 0 < fee q φ v j (F o),
        S.Ready D (C.law q φ (hf o ho) hp) (f o) := by
  obtain ⟨S,launch,h⟩ := C.launch_at q φ proj (hi (width v) j) (tick_hi v j).symm
    C.right (interval v j) hb hd paid hk
  refine ⟨S,(launch reply.signs).2,fun o ho => ?_⟩
  rw [reply.same o ho]
  obtain ⟨c,hc⟩ := he o ho
  suffices ∀ G : Finset ι → ℝ, G = (fun a => f o (proj a) - c) →
      ∀ hg : IsSubmodular G, ∀ hp : 0 < fee q φ v j G,
        S.Ready (launch (observe M.target (f o) l)).2 (C.law q φ hg hp) (f o) from
    this (F o) hc (hf o ho)
  rintro G rfl hg
  exact (h (f o) c hg).2

end
end SFM.FilterMesh.Cell
