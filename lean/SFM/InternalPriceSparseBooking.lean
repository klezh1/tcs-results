module

public import SFM.InternalPriceSparseInstall
public import SFM.InternalPriceGeometry
public import SFM.SparseBooking
public import SFM.SparseMaskSize

/-!
# Physical bookings on the activated sparse tiles

The clock, the physical row jobs and the installed comparison list use
the same ticket and phases. Zero rows remain in this common index.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate Sparse.Parity PressureAssembly BaseField InternalPrice InformationCost
open scoped Classical
noncomputable section

variable {V Ω σ κ α β : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d b : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  [LinearOrder β] {r : α ↪ β} (A : Frame P.layout r (scale P k) Ω)
  (Y : R.Plans P) (Q : Strips.Decisions A Y)
  (j : Entries V κ n) (i : R.Groups j)
  (S : Sparse.Subdivision s b) (hc : 2 * Boost.distortion (Fintype.card V) ≤ s.p 1)
  (hs : Fintype.card α ≤ n) (x t : Rows (n^2) → Fin (R.phaseCount j i))

abbrev sparseJob (w : Rows (n^2)) :=
  Plan.rowJob A (Q j) i (R.prepared P j i S hc) (Sparse.reference P.layout hs) x t w

abbrev booking (phase : Instruction α P.Index → ℝ)
    (hphase : ∀ w, (R.sparseJob P A Y Q j i S hc hs x t w).T.supports phase) :=
  Plan.booking A (Q j) i (R.prepared P j i S hc)
    (Sparse.reference P.layout hs) x t phase hphase

theorem booking_cost (w : Rows (n^2))
    (v : P.Index) (hv : v ∈ Sparse.Parity.selected (R.height j i) i.2 w P.layout.q P.layout.order)
    (u : P.Index) (hu : u ∈ Sparse.Parity.selected (R.height j i) i.2 w P.layout.q P.layout.order) :
    (scale P k).cost (some v) (some u) ≤ (R.sparseJob P A Y Q j i S hc hs x t w).S.cost v u :=
  Plan.booking_cost A (Q j) i (R.prepared P j i S hc) (Sparse.reference P.layout hs)
    x t (fun _ _ => min_le_left _ _) w v hv u hu

def booking_installed (h : Large s n) (hm : Fintype.card V ≤ n+2)
    (hk : ((univ.image H.q).card : ℝ) ≤ 863 * s.p 31999680) :
    Install.Family s n (fun w => (R.sparseJob P A Y Q j i S hc hs x t w).T.acts) := by
  have hi : Fintype.card P.Index ≤ n := by
    rw [Fintype.card_coe]
    exact card_image_le.trans (card_univ.le.trans hs)
  have hR : 0 < R.height j i := (R.sparseBands P j i).positive
  have hu : R.height j i / (R.height j i / b) ≤ s.p 65 := by
    rw [div_div_eq_mul_div,mul_comm, mul_div_cancel_right₀ _ hR.ne']
    exact S.upper.trans (s.mono (by decide))
  exact Sparse.Parity.installed P.layout i.2 (R.sparseJob P A Y Q j i S hc hs x t)
    h hR hi (h.sparse_pool hm hi R.tick) (P.profile_count hk) hu

end
end SFM.LiveProgress.Reset.Design
