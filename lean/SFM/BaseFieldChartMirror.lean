module

public import SFM.BaseFieldChart

/-!
# Installing comparisons through a chart

The public choice uses only an ordinal scene. The ambient order is
recovered by mapping that ordinal interval into its layout segment.
-/

@[expose] public section
namespace SFM.Repair.Port.Mirror
open Finset BaseField Interleave PriceTransport PriceTransport.Pass BaseField.Slots
open scoped Classical
noncomputable section

variable {m : ℕ} {α ι γ Z : Type} [DecidableEq α] [Fintype γ] [DecidableEq γ] [Fintype Z]
    {L : Port (Fin m) α ι} {R : Scene (Fin m) (Fin m) (Fin m) Z} {S : Scene α ι γ Z}
    (M : Mirror L R S)

include M

theorem stock (hl : R.label = id) (hs : S.Stock) : R.Stock := by
  constructor
  · exact (Fintype.card_congr M.e).le.trans (hs.size.trans_eq M.n.symm)
  · intro i j h
    have hm := M.distance i j
    rw [Scene.cost,Scene.cost,hl,id_eq,id_eq,← M.label,← M.label,hl,id_eq,id_eq] at hm
    rw [M.d]
    exact (hs.separated _ _ (M.e.injective.ne h)).trans hm

theorem segment (hl : R.label = id) (hs : S.Stock) : R.Segment ∅ (List.finRange m) := by
  have hh := M.stock hl hs
  refine ⟨List.nodup_finRange _,by simp,?_,?_⟩
  · simpa using hh.size
  · intro i _ j _ hij
    rw [Scene.cost,hl,id_eq,id_eq]
    exact hh.separated _ _ hij

theorem ordered {u : List ι} (hu : (List.finRange m).map L.e = u) (ho : S.Ordered u) :
    R.Ordered (List.finRange m) := by
  rw [Scene.Ordered,← hu,List.pairwise_map] at ho
  exact ho.imp fun hij => by rw [M.q,M.q,M.label,M.label]; exact hij

variable {u : List ι} (hu : (List.finRange m).map L.e = u)
    (hl : R.label = id) (hs : S.Stock) (ho : S.Ordered u)

def chart : Chart Z := ⟨m,R,M.stock hl hs,M.segment hl hs,M.ordered hu ho⟩

variable [Nonempty Z]

def install : S.Design u :=
  hu ▸ M.extend (M.chart hu hl hs ho).choose

theorem install_built : (M.install hu hl hs ho).Built S.mainWitness L.pre := by
  subst u
  exact M.built_main _ (M.chart rfl hl hs ho).built

theorem install_built_acts :
    (M.install hu hl hs ho).acts =
      (M.chart hu hl hs ho).choose.acts.map (fun I => (L.push I).anchor) := by
  subst u
  exact M.acts _

end
end SFM.Repair.Port.Mirror
