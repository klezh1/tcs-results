module

public import SFM.BaseFieldCatalog
public import SFM.InternalPriceInstallRecord
public import SFM.PriceTransportAdjustmentFits

/-!
# One physical record for every reachable cut

The bounds on the number of pilot addresses are inherited from the
uncut installation. The angular metric need dominate the payment metric
only on actual window members, since all ledger endpoints lie there.
-/

@[expose] public section
namespace SFM.BaseField.Booking
open Finset Slab LiveProgress Interleave InternalPrice FiniteMenu
open FiniteMenu.Catalogue
open scoped Classical
noncomputable section

variable {α ι W σ β Ω : Type} [Fintype α] [Fintype ι] [Fintype σ]
    [DecidableEq α] [DecidableEq ι] [LinearOrder β]
    {D : Layout α ι σ} {r : α ↪ β} {t : Scale ι}
    {V : Frame D r t Ω} {s : Budget.Scale} {n b : ℕ}
    {B Z : W → Type} [∀ w, Fintype (B w)] [∀ w, DecidableEq (B w)]
    [∀ w, Fintype (Z w)] {R : ∀ w, Scene α ι (B w) (Z w)}
    {l : W → List ι} {T : ∀ w, (R w).Design (l w)}
    {P : W → Finset α} {X : V.Windows W} [Fintype W]
    (S : Booking T X P s) {G : Global n} {proj : Finset α → Addr n} {paid : List (Addr n)}

structure Recorded (n : ℕ) (G : Global n) (proj : Finset α → Addr n) (paid : List (Addr n)) where
  family : Install.Family s n (fun w => (T w).acts)
  read : ∀ w, ∀ I ∈ (T w).acts, I.physical D.A proj (S.phase I) ⊆ paid
  prob : ∀ w, Listed G.numbers (X.prob w)
  factor : Listed G.numbers S.d⁻¹
  metric : ∀ w, ∀ i ∈ l w, ∀ j ∈ l w, t.cost (some i) (some j) ≤ (R w).cost i j

def recorded {a : List (Instruction α ι)} (H : Install.Lookup D.A proj a paid)
    (hf : Install.Family s n (fun w => (T w).acts))
    (ha : ∀ w, (T w).acts ⊆ a) (he : S.phase = H.phase)
    (hp : ∀ w, Listed G.numbers (X.prob w)) (hd : Listed G.numbers S.d⁻¹)
    (hc : ∀ w, ∀ i ∈ l w, ∀ j ∈ l w, t.cost (some i) (some j) ≤ (R w).cost i j) :
    S.Recorded n G proj paid where
  family := hf
  read w I hI := by
    obtain ⟨J,hJ,rfl⟩ := List.mem_map.mp hI
    rw [he]
    exact H.paid J.anchor (by rw [J.anchor_anchor]; exact ha w (List.mem_map_of_mem hJ))
  prob := hp
  factor := hd
  metric := hc

namespace Recorded
variable {S} [DecidableEq W] (Y : S.Recorded n G proj paid)
    (R₀ : Install.Reserve s n b) (hs : G.Sized)
    {v : W → List ι} (hv : ∀ w, (T w).Allowed (v w)) (U : Padding D.A l P D.order) (z : Ω)

include Y in
theorem covers : (S.execution hv U).Covers z := S.exterior hv U Y.metric z

include R₀ Y in
theorem cut : Fintype.card ((S.execution hv U).setup z).Address ≤ n^48 :=
  Install.cut_limit _ (S.installed hv U Y.family z) R₀

include Y R₀ hs in
theorem reads : Nonempty (((S.execution hv U).setup z).Record D.A proj G paid) := by
  choose p hp he using Y.prob
  obtain ⟨c,hm,hc⟩ := Y.factor
  have F := S.installed hv U Y.family z
  refine ⟨⟨hs,(Install.cut_count _ F R₀).trans G.ground_le, F.capped, ?_, p, hp, he, c, hm, hc⟩⟩
  intro w I hI
  have hr := Y.read w I.anchor (by rw [← S.anchor hv]; exact List.mem_map_of_mem hI)
  rw [Instruction.physical,I.anchor_reads] at hr
  exact hr

end Recorded
end
end SFM.BaseField.Booking
