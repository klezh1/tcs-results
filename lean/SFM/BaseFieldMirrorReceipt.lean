module

public import SFM.BaseFieldProxyReceipt
public import SFM.BaseFieldMirrorScan
public import SFM.RepairLossQuality

/-!
# Lifting a local priority invoice to an expanded sparse row
-/

@[expose] public section
namespace SFM.Sparse
open Finset BaseField BaseField.Slots PriceTransport
noncomputable section

variable {α ι B Z Z' : Type} [DecidableEq α] [Fintype B] [DecidableEq B]
  [Fintype Z] [Nonempty Z] [Fintype Z'] [Nonempty Z'] {A : ℕ}
  {S : Scene α ι B Z} {P : Finset α} {l : List ι}

theorem quoted_pilot_bound {W : S.Witness Z'} {T : S.Design l}
    (hb : T.Built W P) (hs : S.Segment P l) (ho : S.Ordered l)
    {f : Finset α → ℝ} (hf : IsSubmodular f) {t : Instruction α ι → ℝ}
    (ht : T.good f t) (ha : 0 < A) (hu : S.u = S.h/A)
    {w : ℝ} (hw : w ≤ 2 * S.residual f P l) :
    w + 16 * measuredBill S.atom f (stored t) T.collection + 2 * S.h * S.gap f P l +
      T.L f t / (A:ℝ)^2 ≤ Scene.factor W (SceneScale.depth S.n) *
      (W.J f P l + S.residual f P l + S.h * Folds.gap (S.localTable f P l) S.F S.G) :=
  hb.quoted_quality hs ho hf ht
    (Nat.clog_mono_right 2 ((S.positions_le l).trans (hs.size.trans (depth_cover S.size))))
    (one_le_pow₀ (Nat.one_le_cast.mpr ha)) (Scene.keys_squared S
      (congrArg (· ^ 2) (pitch_eq S.tracks.positive ha hu)).le) hw

end
end SFM.Sparse

namespace SFM.Sparse.Board.Job
open Finset BaseField FiniteMenu FiniteMenu.Catalogue
noncomputable section

variable {ι Y Z V : Type} [Fintype ι] [Fintype Y] [Fintype Z] [Nonempty Z] [DecidableEq V]
    {s : Budget.Scale} {n m e N : ℕ} {u r C : ℝ} {D : ι → ι → ℝ} {q : ι → ℝ}
    {A : ι → Finset V} {pre : Finset V} {L : List ι}
    (J : Job Y Z s n r u C D q A pre L) (d : ℕ) (proj : Finset V → Addr n)
    (G : Global n)

theorem mirror_receipt {B δ : Type} [DecidableEq B] [Fintype δ] [DecidableEq δ]
    {P : Repair.Port B V ι} {R : Scene B B δ (Fields ι Y Z)} {l : List B}
    (I : Invoice B m e N)
    (hI : ∀ f, IsSubmodular f → R.loss f ∅ l ≤ I.value f ∧ I.value f ≤ 2 * R.residual f ∅ l)
    (hm : m ≤ G.bound) (hd : 2^e ≤ G.bound) (hn : N ≤ G.bound)
    (hf : Listed G.numbers (2*J.S.h)) (hu : u = r / d)
    (ht : Schedule.Fits J.T.acts G) (hpos : 0 < d)
    (M : P.Mirror R J.S) (hpre : P.pre = pre) (hlist : l.map P.e = L) :
    J.ProxyReceipt d proj G ((I.map P.side).reads proj ++ (J.S.corners pre L proj).toList) := by
  apply J.by_invoice d proj G (I.map P.side) hm hd hn hf ht
  intro f t hs hg
  unfold Scene.Design.invoiceFee
  rw [I.map_value]
  have hc := hI _ (M.submodular hs)
  rw [M.loss,M.residual,hpre,hlist] at hc
  have hr := quoted_pilot_bound J.built J.segment J.ordered hs hg hpos
    (J.pitch.trans (hu.trans (by rw [J.height]))) hc.2
  rw [J.size] at hr
  exact ⟨add_le_add (add_le_add (add_le_add hc.1 le_rfl) le_rfl) le_rfl,hr⟩

end
end SFM.Sparse.Board.Job

