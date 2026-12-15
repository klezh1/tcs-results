module

public import SFM.SlabLocalLive
public import SFM.RelativeGainRemembered

/-!
# Offering the measured slab experiment at a work node

The ordinary prior, retained event, weights, and records in the
entropy test come from one node. The kernel is realized by a legal
candidate of the ordinary menu, including at zero total slab width.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset InformationCost RestrictionAudit LiveProgress RelativeGain SlabLocal
open scoped Classical
noncomputable section

variable {n T : ℕ} {Ω : Type} [Fintype Ω] {H : Ground n → Type}
    (M : FiniteMenu.Global n) (x : Ω → {f : SetAt n → ℝ // IsSubmodular f})
    (B : Type) [Fintype B] (s : Budget.Scale) (u : Node T Ω H) (hu : u.positive)
    {g : Ground n} (E : Epoch g Ω) (ha : E.admitted (u.rows hu) s)
    {ι σ β : Type} [Fintype ι] [Fintype σ] [DecidableEq ι] [LinearOrder β]
    {D : Slab.Layout (Fin E.restriction.size) ι σ}
    {r : Fin E.restriction.size ↪ β} {t : Slab.Scale ι}
    (L : Site.Reached (supported (u.rows hu) E.keep (E.retained_pos _ s ha))
      (fun a => (x a).val) M.target u.paid E.restriction D)
    (V : L.site.Measurements r t)

theorem slab_at_node {a b : ℕ} {d : H g}
    (ht : a ≤ T) (hd : dated a u) (hb : b < T) (hm : Remembered u)
    (hs : u.data.stage = .work g b E d)
    (stable : E.Stable (fun i => designated (x i).val) (u.rows hu) s)
    (hn : s.n = n) (hk : Fintype.card σ ≤ n) (large : 1024 ≤ s.p 1)
    (hlo : s.p (-31999681) ≤ t.w) (hhi : t.w ≤ 2*s.p (-31999680))
    (hreg : ∀ z, ((D.region z).card : ℝ) ≤ 2*s.p 32000)
    (hsep : Separation s D (u.rows hu) E.keep (fun i => labelsAt x (E.address i)))
    (W : σ → Kernels.Form (SetAt n)) (hw : ∀ z, W z ∈ M.measured)
    (hl : ∀ z, (W z).Supported u.paid)
    (hcal : ∀ i ∈ V.frame.ν.support,
      Valid E.restriction.labels D (x i).val (L.L i) ∧
        ∀ z, (W z).eval (x i).val = L.L i z)
    (hθ : LiveProgress.Reply.Paid (ν := V.frame.ν) (f := fun i => (x i).val)
      (l := u.paid) M.decisions V.frame.θ) (h : V.frame.Positive) :
    V.frame.SlabTest s (testsAt M x B s u hu) := by
  obtain ⟨hv,hr,he⟩ := at_visit (E := E) (M := M) L V h hn hk large hlo hhi hreg W hw hl hcal hθ
  let R := (source T Ω H).now u
  have ht' : R.time ≤ T := hd.1.trans_le ht
  have heq : R.weight R.time = u.weight := (source T Ω H).now_weight u
  have hw' : ∀ i, (u.rows hu).p i = R.weight R.time i / ∑ j, R.weight R.time j := by
    rw [heq]
    exact fun _ => rfl
  obtain ⟨b',hg⟩ := hm.registered hd hb hs
  have c := E.rows (u.rows hu) (fun i => designated (x i).val) hn ht'
    R.weight R.fresh hw' ⟨b',fun i _ => hg i⟩ ha stable
  have hsize : Fintype.card (Fin E.restriction.size) ≤ n := by
    rw [Fintype.card_fin]
    exact E.restriction.size_le
  have hw₀ : ∀ i, 0 ≤ R.weight R.time i := by rw [heq]; exact hu.1
  obtain ⟨Y,p,hp⟩ := hv.physical (Draw := B) (Data := Unit) c rfl (E.launch_bit L V)
    hsep.supported x (expand E.restriction.labels) hsize M.slab hr W
    (M.amounts hw (hk.trans M.ground_le)) hl he hw₀ ∅
  have result := hp (fun _ _ _ _ => ())
  rw [heq] at result
  obtain ⟨ha',hb',hl'⟩ := offer_bounds hn hk large
  let e : TrialAt M x B s u := Candidate.physical (M.observation.exactProblem IsSubmodular)
    x B s (n^50) u hu p ∅ (allowance s) le_rfl ha' hb' hl'
  exact result.extend (fun _ => e) (fun _ => le_rfl) (fun _ => le_rfl)

end
end SFM.Prior.Control
