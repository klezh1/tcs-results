module

public import SFM.BaseFieldExterior
public import SFM.SparseCanonSame

/-!
# Local comparison data for the common stored phase

Deleting the trial-dependent masks keeps the original position range.
The stored fields contain all the tie coordinates up to translation,
so they still witness the full payment geometry.
-/

@[expose] public section
namespace SFM.Sparse
open Finset BaseField BaseField.Slots Repair
open scoped Classical
noncomputable section

namespace Canon
variable {s : Budget.Scale} {Y X Z : Type} {n N l l' : ℕ}
    {a b u h a' b' u' h' C : ℝ}
    (K : Canon s (Y ⊕ X) Z n N l a b u h C)

def Stored : Prop :=
  ∀ z, ∃ t : X, ∀ i j, K.main (.inr t) i - K.main (.inr t) j = K.tie z i - K.tie z j

theorem Stored.fine {K : Canon s (Y ⊕ X) Z n N l a b u h C} (g : K.Stored) : K.Fine := by
  intro z
  obtain ⟨t,h⟩ := g z
  exact ⟨.inr t,h⟩

def persistent : Y ⊕ X → Fin l → ℝ :=
  Sum.elim (fun _ => 0) (fun t => K.main (.inr t))

theorem persistent_tracks : Tracks N a b u K.q K.persistent := by
  refine ⟨K.tracks.positive,K.tracks.low,K.tracks.high,?_⟩
  rintro i ⟨v | v,j⟩
  · have hp := K.tracks.scores i (.inl v,true)
    have hm := K.tracks.scores i (.inl v,false)
    simp only [score,Bool.false_eq_true,ite_false,ite_true,Pi.add_apply,Pi.sub_apply] at hp hm
    cases j <;> simp only [score,Bool.false_eq_true,ite_false,ite_true,
      persistent,Sum.elim_inl,add_zero,sub_zero] <;>
      constructor <;> linarith only [hp,hm]
  · have he := K.tracks.scores i (.inr v,j)
    cases j <;> exact he

def common (g : K.Stored) : Canon s (Y ⊕ X) Z n N l a b u h C :=
  { K with
    F := ∅
    G := ∅
    main := K.persistent
    tracks := K.persistent_tracks
    realized := by
      obtain ⟨D,hd,hq,hf⟩ := K.realized
      refine ⟨D,⟨hd.metric,hd.bounded,?_,hd.tie⟩,hq,hf⟩
      intro i j
      obtain ⟨z,hz⟩ := hd.tie i j
      obtain ⟨t,ht⟩ := g z
      refine ⟨.inr t,?_⟩
      change D i j ≤ C * |K.main (.inr t) i - K.main (.inr t) j|
      rw [ht]
      exact hz }

theorem common_fine (g : K.Stored) : (K.common g).Fine := by
  intro z
  obtain ⟨t,ht⟩ := g z
  exact ⟨.inr t,ht⟩

theorem common_same (K' : Canon s (Y ⊕ X) Z n N l' a' b' u' h' C)
    (g : K.Stored) (g' : K'.Stored) (hl : l = l') (ha : a = a') (hb : b = b')
    (hu : u = u') (hh : h = h')
    (hq : ∀ i, K.q i = K'.q (Fin.cast hl i))
    (hm : ∀ t i, K.main (.inr t) i = K'.main (.inr t) (Fin.cast hl i))
    (ht : ∀ t i, K.tie t i = K'.tie t (Fin.cast hl i)) :
    (K.common g).Same (K'.common g') hl := by
  refine ⟨ha,hb,hu,hh,hq,?_,ht,fun _ => iff_of_false (notMem_empty _) (notMem_empty _),
    fun _ => iff_of_false (notMem_empty _) (notMem_empty _)⟩
  rintro (t | t) i
  · rfl
  · exact hm t i

end Canon
namespace Board.Prepared
open Parity
variable {α Y Z : Type} [Fintype α] [DecidableEq α] [Fintype Y] [Fintype Z]
    {s : Budget.Scale} {n m N M : ℕ} {D : α → α → ℝ} {q : α → ℝ}
    {y : Y → α → ℝ} {z : Z → α → ℝ} {a δ u R C : ℝ} {L : List α}
    (B : Prepared s n m N a δ u R C D q y z)
    (hall : ∀ i, i ∈ L) (hnd : L.Nodup) (hs : L.Pairwise fun i j => q j ≤ q i)
    (hl : L.length ≤ n) (p : Fin 2) (w : Rows M) (j k : Fin m)
    (F G : Finset (Region R p w q))

omit [DecidableEq α] [Fintype Y] [Fintype Z] in
theorem canon_stored (hr : R ≤ s.n ^ ((-1:ℝ)/3)) :
    (B.canon hall hnd hs hl p w j k F G).Stored := by
  intro t
  refine ⟨.inl t,?_⟩
  intro i v
  let r := (selected R p w q L).get
  change old s R a δ u k z t (r i) - old s R a δ u k z t (r v) = z t (r i) - z t (r v)
  rw [old,ite_eq_left hr,difference]

end Board.Prepared
end
end SFM.Sparse

