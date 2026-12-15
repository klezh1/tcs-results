module

public import SFM.BaseFieldDesign
import Mathlib.Tactic.Positivity

/-!
# A public installation exists for every ordered segment

The proof combines the balanced stable sort with the two independent
collections and the array of terminal comparisons. No phase, table or
post-installation permutation is needed to choose the comparison list.
-/

@[expose] public section
namespace SFM.BaseField.Scene
open Finset Interleave PriceTransport Slots
noncomputable section

variable {α ι B Z Z' : Type} [DecidableEq α] [Fintype B] [DecidableEq B] [Fintype Z]
    [Fintype Z'] {R : Scene α ι B Z} {P : Finset α} {l : List ι}

theorem positions_le (R : Scene α ι B Z) (l : List ι) : R.positions l ≤ l.length := by
  rw [positions,Runs.occupied]
  exact (List.toFinset_card_le _).trans_eq (List.length_map _)

theorem positions_nil (h : R.positions l = 0) : l = [] := by
  rw [positions,Runs.occupied,card_eq_zero,List.toFinset_eq_empty_iff] at h
  simpa using h

theorem Bands.zero (B' : R.Bands l) (hz : R.positions l = 0) : B'.n = 0 ∧ B'.m = 0 := by
  have hn {k : ℕ} (L : Fin k → List ι) (c : ℕ) (he : rows L = R.band l c)
      (hu : ∀ i, R.Uniform (L i)) : k = 0 := by
    by_contra h
    let i : Fin k := ⟨0,Nat.pos_of_ne_zero h⟩
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (hu i).1
    have hm : x ∈ rows L := List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,hx⟩
    rw [he,R.band_mem] at hm
    exact List.not_mem_nil (positions_nil hz ▸ hm.1)
  exact ⟨hn _ _ B'.first B'.lkeys,hn _ _ B'.second B'.rkeys⟩

variable [Fintype ι] [DecidableEq ι] [Nonempty Z] [Nonempty Z']

set_option maxHeartbeats 1000000 in
theorem build (W : R.Witness Z') (hs : R.Stock) (h : R.Segment P l)
    (ho : R.Ordered l) (B' : R.Bands l) :
    ∃ T : R.Design l, T.bands = B' ∧ T.Built W P := by
  obtain ⟨s,rs,ls,ns,cs⟩ := install_sort W hs h ho
  obtain ⟨a,c,ra,rc,na,nc,ca,cc,exec⟩ :=
    terminal (B'.segment h) B'.lkeys B'.rkeys
  let T : R.Design l := ⟨B',s,a,c⟩
  refine ⟨T,rfl,(rs.append (ra.append rc)).anchors,?_,?_,?_,
    (fun f hf => (cs f hf).1),(fun f hf => (cs f hf).2),?_,?_⟩
  · change ((s ++ (a ++ c)).map Instruction.anchor).length ≤ _
    rw [List.length_map,List.length_append,List.length_append,na,nc,totalCalls]
    have h₁ := B'.lcount
    have h₂ := B'.rcount
    have h₃ := Nat.mul_le_mul h₁ h₂
    rw [sq]
    omega
  · intro hz
    have hn := B'.zero hz
    rw [hz,callsAt,Nat.mul_zero,Nat.zero_mul] at ns
    rw [hn.1,hn.2] at na nc
    apply List.length_eq_zero_iff.mp
    change ((s ++ (a ++ c)).map Instruction.anchor).length = 0
    rw [List.length_map,List.length_append,List.length_append,na,nc]
    omega
  · intro v hv
    obtain ⟨L',R',p,hl,hr,hL,hR⟩ := hv
    obtain ⟨b,hb,rb,eb,pb⟩ := exec L' R' hl hr v p hL hR
    have hl' : Ledger R.atom P (R.sorted l) (Design.output R l v) b := by
      rw [B'.split]
      exact hb.extend _ _
    refine ⟨s ++ b,ls.join hl',rs.append rb,?_,?_⟩
    · change (s ++ b).map Instruction.anchor = (s ++ (a ++ c)).map Instruction.anchor
      rw [List.map_append,List.map_append,eb]
    · intro f hf t ht
      have hp := pb f hf t (Design.supports.collection ht)
      rw [B'.rectangle, mul_comm _ (2 * R.h)] at hp
      have he : R.score f P (Design.output R l v) - R.score f P (R.sorted l) =
          R.score f (Bands.start R l P) v - R.score f (Bands.start R l P) B'.middle :=
        B'.change hb.perm P f
      unfold Bands.middle at he
      rw [← he] at hp
      dsimp only [Design.M,loss,T]
      linarith only [(abs_le.mp hp).1]
  · intro f hf
    exact (ca f hf).trans (mul_le_mul_of_nonneg_left (B'.residual h hf) R.collectionFactor_nn)
  · intro f hf
    have hn : (B'.n:ℝ)*B'.m ≤ (R.keys.length:ℝ)^2 := by
      rw [sq]
      exact mul_le_mul (Nat.cast_le.mpr B'.lcount) (Nat.cast_le.mpr B'.rcount)
        (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have ht : 0 ≤ R.collectionFactor *
        (R.residual f P l + 30 * mult Z * (R.h * R.gap f P l)) :=
      mul_nonneg R.collectionFactor_nn (add_nonneg (h.residual_nn hf)
        (mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans (mult_ge Z)))
          (mul_nonneg (R.tracks.positive.le.trans R.pitch) (R.gap_nn P l hf))))
    exact (cc f hf).trans ((mul_le_mul_of_nonneg_left (B'.target h hf) (by positivity)).trans
      (mul_le_mul_of_nonneg_right hn ht))

theorem install_window (W : R.Witness Z') (hs : R.Stock) (h : R.Segment P l)
    (ho : R.Ordered l) : ∃ T : R.Design l, T.Built W P := by
  obtain ⟨B'⟩ := R.split_exists l
  obtain ⟨T,_,ht⟩ := build W hs h ho B'
  exact ⟨T,ht⟩

end
end SFM.BaseField.Scene
