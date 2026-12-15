module

public import SFM.InternalPriceSortedAt
public import SFM.BaseFieldBuild

/-!
# A design carrying the prescribed canonical sorting list

Terminal collection and crossing may be paid afresh. A position change
only requires replacing the canonical ties and merges on its path.
-/

@[expose] public section
namespace SFM.BaseField.Scene
open Finset Interleave PriceTransport Slots Runs
open scoped Classical
noncomputable section

variable {α ι B Z Z' : Type} [DecidableEq α] [Fintype B] [DecidableEq B] [Fintype Z]
    [Fintype Z'] {R : Scene α ι B Z} {P : Finset α} {l : List ι}
    [Nonempty Z] [Nonempty Z'] (W : R.Witness Z') (hs : R.Stock) (h : R.Segment P l)
    (ho : R.Ordered l)

def sortedWord (P : Finset α) (ho : R.Ordered l) :=
  sortAt W P (Nat.clog 2 (R.positions l)) (Runs.chunks (R.q ∘ R.label) ho).choose

include hs h in
theorem sortedWord_valid :
    SortedAt W P l (Nat.clog 2 (R.positions l)) (R.positions l) (sortedWord W P ho) := by
  let r := (Runs.chunks (R.q ∘ R.label) ho).choose
  have hf : r.flatten = l := (Runs.chunks (R.q ∘ R.label) ho).choose_spec.1
  have hn : r.length = R.positions l := (Runs.chunks (R.q ∘ R.label) ho).choose_spec.2.1
  have hg := sortAt_valid W hs (P := P) (Nat.clog 2 (R.positions l)) r (by rwa [hf])
    (by rwa [hf]) (Runs.chunks (R.q ∘ R.label) ho).choose_spec.2.2
    (by rw [hn]; exact Nat.le_pow_clog (by decide) _)
  rw [hf,hn] at hg
  exact hg

variable [Fintype ι] [DecidableEq ι]

include hs h in
set_option maxHeartbeats 1000000 in
theorem fixed_install :
    ∃ T : R.Design l, T.Built W P ∧ T.sorting = sortedWord W P ho ∧
      T.collection.length + T.crossing.length ≤ 2*R.keys.length + R.keys.length^2 := by
  obtain ⟨B'⟩ := R.split_exists l
  let s := sortedWord W P ho
  obtain ⟨rs,ls,ns,cs⟩ := sortedWord_valid W hs h ho
  change s.length ≤ R.callsAt (Nat.clog 2 (R.positions l)) (R.positions l) at ns
  obtain ⟨a,c,ra,rc,na,nc,ca,cc,exec⟩ :=
    terminal (B'.segment h) B'.lkeys B'.rkeys
  let T : R.Design l := ⟨B',s,a,c⟩
  refine ⟨T,⟨(rs.append (ra.append rc)).anchors,?_,?_,?_,
    (fun f hf => (cs f hf).1),(fun f hf => (cs f hf).2),?_,?_⟩,rfl,?_⟩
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

  · change a.length + c.length ≤ _
    have hn := Nat.mul_le_mul B'.lcount B'.rcount
    rw [sq]
    have h₁ := B'.lcount
    have h₂ := B'.rcount
    omega

def fixedDesign := (fixed_install W hs h ho).choose

theorem fixedBuilt : (fixedDesign W hs h ho).Built W P :=
  (fixed_install W hs h ho).choose_spec.1

theorem fixedSort : (fixedDesign W hs h ho).sorting = sortedWord W P ho :=
  (fixed_install W hs h ho).choose_spec.2.1

theorem fixedTerminal :
    (fixedDesign W hs h ho).collection.length + (fixedDesign W hs h ho).crossing.length ≤
      2*R.keys.length + R.keys.length^2 :=
  (fixed_install W hs h ho).choose_spec.2.2

end
end SFM.BaseField.Scene
