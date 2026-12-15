module

public import SFM.CenterUpdateEdges
public import SFM.RelativeGainPrior
public import SFM.LiveProgressMargins

/-!
# Geometry in the actual retained frame

A frame records a minimizer set for each world. If its labels have the
observed membership bits on the retained event, the frame means are
exactly the retained means used to build this layout, and the edge
probabilities of every setting have already been certified.
-/

@[expose] public section
namespace SFM.CenterUpdate.Current.Active
open Finset Budget Movement SlabSlack LiveProgress
open scoped Classical
noncomputable section

variable {V Ω σ κ α β F J : Type*} [Fintype V] [Fintype Ω] [Fintype κ] {s : Scale}
    {H : Current s V Ω σ κ} [Fintype α] [DecidableEq α] [Fintype σ] [LinearOrder β]
    (P : H.Active α) {r : α ↪ β} {t : Slab.Scale P.Index}

/-- The agreement required of a recorded minimizer is only on the
retained support. -/
structure OnRows (A : Frame P.layout r t Ω) : Prop where
  positive : 0 < prob H.now.law.p (fun o => H.now.G o ∧ 0 < H.now.law.p o)
  law : A.ν = PriceTransport.Channel.restrict H.now.law
    (fun o => H.now.G o ∧ 0 < H.now.law.p o) positive
  bits : ∀ x o, o ∈ A.ν.support → (x ∈ (A.V o).X ↔ H.now.X (P.vertex x) o = true)

namespace OnRows
variable {P} {A : Frame P.layout r t Ω} (R : P.OnRows A)
include R

theorem bit (x : α) (o : Ω) (ho : o ∈ A.ν.support) :
    Posterior.bit (A.V o).X x = flag (fun y => H.now.X (P.vertex x) y = true) o := by
  cases hx : H.now.X (P.vertex x) o <;> simp [Posterior.bit,R.bits x o ho,hx,flag]

omit [Fintype α] [DecidableEq α] [Fintype σ] [LinearOrder β] R in
theorem mass : prob H.now.law.p (fun o => H.now.G o ∧ 0 < H.now.law.p o) = H.now.z := by
  unfold Visit.z prob
  refine sum_congr rfl fun o _ => ?_
  rcases (H.now.law.nonneg o).eq_or_lt with ho | ho
  · rw [← ho,zero_mul,zero_mul]
  · simp [flag,ho]

theorem means : A.p = P.retained := by
  funext x
  change A.ν.mean (fun o => Posterior.bit (A.V o).X x) = H.now.q (P.vertex x)
  rw [← RelativeGain.Rows.kept A.ν R.law,Movement.retained,
    Visit.q,Movement.center,Movement.ones,mass (H := H)]
  unfold avg Movement.prob
  apply congrArg (· / H.now.z)
  refine sum_congr rfl fun o _ => ?_
  rcases (H.now.law.nonneg o).eq_or_lt with ho | ho
  · rw [← ho,zero_mul,zero_mul]
  dsimp only
  by_cases hg : H.now.G o
  · rw [R.bit x o (RelativeGain.Rows.support A.ν R.law ⟨hg,ho⟩)]
    simp [flag,hg,ho]
  · simp [flag,hg]

theorem distance (x y : α) :
    A.ν.mean (fun o => Pressure.disagreement (A.V o).X x y) = H.now.raw (P.vertex x) (P.vertex y) := by
  rw [← RelativeGain.Rows.distances A.ν R.law (fun o => (A.V o).X)
    (fun x => H.now.X (P.vertex x)) R.bit x y,RelativeGain.distance,mass (H := H),
    Visit.raw,Visit.g,Movement.gap_eq,Movement.gap_eq]
  refine congrArg (· / H.now.z) (sum_congr rfl fun o _ => ?_)
  rcases (H.now.law.nonneg o).eq_or_lt with ho | ho
  · rw [← ho,zero_mul,zero_mul]
  · simp [flag,ho]

theorem control (D : A.Setting J) (h : A.Positive) :
    (D.family h).EdgeControl (s.p 32000) (s.p (-31680000)) :=
  P.edge_control (D.family h) R.distance

end OnRows

variable [Fintype F] [Nonempty F]
    (hw : t.w = s.p (-31999680)) (hg : t.g₀ = s.p (-32000704)) (hk : t.κ = s.p (-1025))
    (E : Embedding P.metric F (32*s.p (-1)))

def for_means {p : α → ℝ} (h : p = P.retained) : SlabSlack.Geometry P.layout t p F :=
  h.symm ▸ P.geometry t hw hg hk E

theorem for_means_fields {p : α → ℝ} (h : p = P.retained) :
    let G := P.for_means hw hg hk E h
    G.metric = P.metric ∧ G.cost = P.cost ∧ G.fields = E.fields ∧ G.c = P.individual ∧
      G.contrastError = s.p (-32607999) ∧ G.lip = s.p (-3) ∧ G.d = Nat.clog 2 (Fintype.card P.Index) := by
  subst p
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem sizes (A : Frame P.layout r t Ω) (R : P.OnRows A)
    (hN : (A.N : ℝ) ≤ s.p 160001) : A.Sizes s (P.for_means hw hg hk E R.means) := by
  obtain ⟨_,_,_,_,he,hl,_⟩ := P.for_means_fields hw hg hk E R.means
  exact ⟨hN,hw.le.trans (s.mono (by decide)),he.le,hl.le.trans (s.mono (by decide))⟩

end
end SFM.CenterUpdate.Current.Active
