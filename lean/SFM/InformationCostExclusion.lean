module
public import SFM.InformationCostProbeCurrent

/-!
# Remembering the first exclusion

After the quiet decision, every retained row avoids the original
loss at the sampled paid set. The ordinary matching ledger and the
conditional register data can still change. The exclusion depends
only on the frozen prior, the epoch, and the original witness.
-/

@[expose] public section
namespace SFM.Prior.Control.File
open RestrictionAudit
open EpochCounts (Grid)
open Resample (Law)
open scoped Classical
noncomputable section

variable {n : ℕ} {ι : Type} [Fintype ι] {s : Budget.Scale}
    {G : Grid s n} {C : Ground n → Type} {g : Ground n}
    {π : Input n ι} {b : ℕ} {E E' : Epoch g ι} {f f' : File s G ι C g}

def Screened (f : File s G ι C g) (π : Input n ι) (b : ℕ) (E : Epoch g ι) :=
  ∀ ho : f.registers.frozen.Open (target π), ¬f.pending →
    ∀ i, E.keep i → ¬Probe.loss π (Probe.standard b ho) f.widths.witness i

namespace Screened

theorem init (hp : f.pending) : f.Screened π b E := fun _ h => (h hp).elim

private def excluded (G : Grid s n) (g : Ground n) (π : Input n ι) (b : ℕ)
    (μ : Law ι) (w : SetAt n) (i : ι) :=
  ∀ ho : (Frozen.start s G g μ).Open (target π),
    ¬Probe.loss π (show ((Frozen.start s G g μ).epoch (target π) b ho).Standard
      from ⟨rfl,rfl⟩) w i

private theorem criterion :
    f.Screened π b E ↔
    (¬f.pending → ∀ i, E.keep i → excluded G g π b f.prior f.widths.witness i) := by
  constructor
  · intro h hp i hi ho
    exact h ⟨ho.hn,ho.scale,ho.poly,ho.separated⟩ hp i hi
  · intro h ho hp i hi
    exact h hp i hi ⟨ho.hn,ho.scale,ho.poly,ho.separated⟩

theorem transfer (h : f.Screened π b E) (hμ : f'.prior = f.prior)
    (hw : f'.widths = f.widths) (hp : f.pending → f'.pending)
    (he : ∀ i, E'.keep i → E.keep i) :
    f'.Screened π b E' := by
  rw [criterion] at h ⊢
  intro hn i hi
  rw [hμ,hw]
  exact h (mt hp hn) i (he i hi)

theorem quiet (ho : f.registers.frozen.Open (target π)) (t : ℕ) (ν : Law ι) :
    (f.quiet π b t ν).Screened π b
      (E.shrink fun i => ¬Probe.loss π (Probe.standard b ho) f.widths.witness i) :=
  fun _ _ _ hi => hi.2

end Screened

end
end SFM.Prior.Control.File
