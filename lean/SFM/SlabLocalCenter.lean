module

public import SFM.SlabLocalAnchorTest
public import SFM.CenterUpdateNode
public import SFM.EpochCountsReady

/-!
# Calibrated intra-slab pressure on a maintained center

Only the two aggregate bills and the scalar menu entries are additional
inputs for the price certificate. The width terms are already stored in
the file. The concrete slab test uses this same certificate.
-/

@[expose] public section
namespace SFM.Prior.Control.Center
open Finset RestrictionAudit Slab LiveProgress FiniteMenu
open EpochCounts (Grid)
open CenterUpdate.Host.Epoch.Projection (back)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι β : Type} [Fintype ι] [LinearOrder β] {g : Ground n} {s : Budget.Scale}
    {G : Grid s n} {C : Ground n → Type} {π : Input n ι} {u : Desk T G ι C}
    {hu : u.positive} {b : ℕ} {E : Epoch g ι} {f : File s G ι C g}
    (P : Center π u hu b E f) {M : FiniteMenu.Global n}
    (h : f.Certified M π b u)
    (reply : LiveProgress.Reply P.law (fun i => (π.sample i).val) M.target u.paid)
    (hc : P.Thresholds)
    {r : Fin E.live.size ↪ β} {t : Scale P.projection.active.Index}
    (V : (P.reached h reply hc).site.Measurements r t)

theorem paid_width (z : P.anchor.screen.current.Survivor) :
    LiveProgress.Reply.Paid (ν := P.law) (f := fun i => (π.sample i).val)
      (l := u.paid) M.measured (fun i => (P.reached h reply hc).L i z) :=
  ⟨_,h.paid.measured (back P.anchor.screen z),h.paid.paid _,
    fun i _ => (P.width_eq h reply hc i z).symm⟩

theorem paid_terms (hw : Listed M.numbers t.w) (hg : Listed M.numbers t.g₀)
    (hk : Listed M.numbers t.κ)
    (hB : LiveProgress.Reply.Paid (ν := P.law) (f := fun i => (π.sample i).val)
      (l := u.paid) M.sums V.B)
    (hM : LiveProgress.Reply.Paid (ν := P.law) (f := fun i => (π.sample i).val)
      (l := u.paid) M.sums V.M) :
    V.frame.PaidTerms M (fun i => (π.sample i).val) u.paid :=
  V.paid_terms (h.opened.hn.trans M.ground_le) (P.anchor.slab_count.trans M.ground_le)
    hw hg hk hB hM (P.paid_width h reply hc)

theorem slab_test (B : Type) [Fintype B] {a : ℕ} (ht : a ≤ T) (hd : dated a u)
    (hm : Remembered u) (hw : t.w = s.p (-31999680))
    (paid : V.frame.PaidTerms M (fun i => (π.sample i).val) u.paid)
    (hp : V.frame.Positive) :
    V.frame.SlabTest s (testsAt M π.sample B s u hu) := by
  have ht' := hd.1.trans_le ht
  have hd' : dated u.data.past.time u := hd.1.symm ▸ hd
  have hb := (P.legal.work _ _ _ _ P.stage).1.trans_le ht'
  have hc₀ := EpochCounts.clock_huge n
  have hl : 1024 ≤ s.p 1 := hc₀.trans
    ((le_self_pow₀ ((by norm_num : (1:ℝ) ≤ 1024).trans hc₀) (by decide : 4 ≠ 0)).trans
      h.opened.poly)
  exact P.anchor.slab_test (x := π.sample) (M := M) P.valid P.stable
    (P.reached h reply hc) V B ht' hd' hb hm P.stage hl
    ((s.mono (by decide : (-31999681 : ℤ) ≤ -31999680)).trans_eq hw.symm)
    (hw.trans_le (le_mul_of_one_le_left (s.nn _) one_le_two))
    h.paid (fun i hi => h.good i ((P.kept i).mp hi).2)
    (fun i _ z => (P.width_eq h reply hc i z).symm) paid hp

end
end SFM.Prior.Control.Center
