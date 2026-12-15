module

public import SFM.PriceTransportSeries
public import SFM.PriceTransportSize
public import SFM.RestrictionAuditSetupCase

/-!
# Absolute-price calibration on a finite family of public policies

A public stamp can be used to reconstruct an actual paid series, with
the same upper bound for every table yielding that stamp. Accuracy of
the older bank is charged once, at bank creation. A later miss event
counts only failures after assuming accuracy of that bank.
-/

@[expose] public section
namespace SFM.PriceTransport.Model
open Finset Slab SlabSlack MeasuredSample RestrictionAudit
open MeasuredSample.Mesh.Bin
open scoped Classical
noncomputable section

structure Schedule (β : Type) where
  m : ℕ
  N : ℕ
  L : ℕ
  R : ℕ
  k : ℕ
  J : ℕ
  B : ℕ
  C : ℝ
  q : ℕ
  b : ℕ
  r : ℕ
  δ : ℝ
  μ : SlabSlack.Law ℝ
  stock : Finset (Setup.Stamp β)
  Q : Table β → Prop

variable {α β γ ι Z : Type} [Fintype α] [Fintype β] [Fintype ι] [Fintype Z]
    [DecidableEq α] [DecidableEq β] [DecidableEq ι] [LinearOrder γ]
    (A : Model α β γ ι Z) (p : Schedule β)

def condition (t : ℝ) (f : Table β) (a : A.Series p.N t) :=
  p.Q f → A.Correct p.N p.L t f a

abbrev archivePaid := A.Saved p.N p.L p.R p.k
abbrev price := A.cap p.N p.L p.J p.B

def accepts :=
  Setup.accept (Setup.available p.μ (Setup.menus (A.archivePaid p) (A.condition p)
    (A.price p) p.stock))

def lottery (h : History β) :=
  Setup.select p.μ (A.archivePaid p) (A.condition p) (A.price p) p.stock h p.q p.b p.r p.δ

def records (s : Setup.Stamp β) : Σ t, A.Series p.N t :=
  let : Nonempty (Σ t, A.Series p.N t) := ⟨⟨0,fun i => Bundle.blank (A.localType i 0)⟩⟩
  Setup.unpack p.μ (A.archivePaid p) (A.condition p) (A.price p) s

def sample (s : Setup.Stamp β) :=
  A.pair p.N p.L p.J p.B (A.records p s).1 (A.records p s).2

def ceiling (D : ι → ι → ℝ) (L₀ : ℝ) (f : Table β) :=
  16 * ((p.N : ℝ) + 1) * multiplier α Z p.L p.J * p.B *
    Mesh.target A.radii A.center A.live (A.table f) (A.reference f) D L₀

def successful (D : ι → ι → ℝ) (L₀ : ℝ) (f : Table β) (s : Setup.Stamp β) :=
  p.Q f → Setup.hit f s ∧ s.cost f ≤ A.ceiling p D L₀ f

def Schedule.risk (p : Schedule β) := ((p.r:ℝ)+1) * p.δ + (1/2:ℝ)^(p.r+1)

structure Installation (h : History β) : Prop where
  rate : Rate ι p.m p.L p.J p.C
  phases : Mesh.Phases p.μ A.fields p.N
  small : p.δ ≤ 1/4
  policy : Setup.Task p.μ (A.archivePaid p) (A.condition p) (A.price p) p.stock h p.q p.b p.δ

variable {A p} {h : History β} {f : Table β} {s : Setup.Stamp β}
  {D : ι → ι → ℝ} {C₀ L₀ : ℝ}

theorem unpack (hs : A.accepts p h s) :
    (A.records p s).1 ∈ p.μ.support ∧
      A.archivePaid p (A.records p s).1 h (A.records p s).2 ∧
      A.price p (A.records p s).1 (A.records p s).2 = s.cost ∧
      ∀ f, (p.Q f → A.Correct p.N p.L (A.records p s).1 f (A.records p s).2) = Setup.hit f s := by
  let : Nonempty (Σ t, A.Series p.N t) := ⟨⟨0,fun i => Bundle.blank (A.localType i 0)⟩⟩
  obtain ⟨hp,hc,ht⟩ :=
    Setup.unpack_ok p.μ (A.archivePaid p) (A.condition p) (A.price p) p.stock hs
  exact ⟨hp.1,hp.2,hc,ht⟩

theorem lottery_in {M : ℕ} (hm : p.μ.support.card ≤ M) :
    A.lottery p h ∈ Setup.experiments p.stock M p.q p.b p.r p.δ :=
  Setup.select_mem hm

variable (hi : A.Installation p h)

include hi

theorem Installation.timed :
    Timed h ((p.r+1)*p.q) ((p.r+1)*(p.b+p.μ.support.card))
      (Ticket (A.accepts p)) (A.lottery p h) :=
  hi.policy.timed p.r

variable (hg : Mesh.Geometry D A.radii A.fields C₀ L₀) (hf : IsSubmodular f)

include hg hf

theorem Installation.over (hq : p.Q f) :
    A.lottery p h f (Selection.bad Setup.Stamp.cost f (A.ceiling p D L₀ f)) ≤
      (1/2)^(p.r+1) := by
  have hm := multiplier_nn α Z p.L p.J
  have hx := hg.rounded A.rank A.radii A.center A.live (A.table f) (A.reference f)
    A.tieValues (B := p.B) hi.phases A.injective (A.submodular hf) (A.normalized f)
    (A.isBase hf) (A.maximizes f) hm
  have ht := hi.policy.guarantee hf p.r
    (fun _ _ => Mesh.envelope_nn A.rank A.radii A.center A.live (A.table f) (A.reference f)
      A.tieValues (A.submodular hf) (A.isBase hf) hm)
    hx (fun _ _ _ _ hs ha => hs.envelope hi.rate hf (ha hq)) hi.small
  unfold ceiling
  rw [show (16 : ℝ) = 4*4 by norm_num, mul_assoc 4 4, mul_assoc 4, mul_assoc 4, mul_assoc 4]
  exact ht

theorem Installation.error :
    A.lottery p h f (miss (A.successful p D L₀ f)) ≤ p.risk := by
  have e := Ticket.expectation hi.timed hf
  by_cases hq : p.Q f
  · refine (e.mono (k := fun s => miss (Setup.hit f) s +
      Selection.bad Setup.Stamp.cost f (A.ceiling p D L₀ f) s) ?_).trans ?_
    · intro s _
      simp only [successful,hq,true_implies,miss,Selection.bad]
      by_cases hx : Setup.hit f s <;> rcases le_or_gt (s.cost f) (A.ceiling p D L₀ f) with hu | hu
        <;> simp [hx, hu, not_lt.mpr, not_le.mpr]
    · rw [e.add]
      exact add_le_add (hi.policy.accuracy hf p.r) (hi.over hg hf hq)
  · have h₀ : 0 ≤ A.lottery p h f (miss (Setup.hit f)) := e.nonneg (fun _ _ => miss_nonneg _ _)
    have hn := h₀.trans (hi.policy.accuracy hf p.r)
    have he : miss (A.successful p D L₀ f) = fun _ => 0 := by
      funext y
      simp [miss,successful,hq]
    rw [he,e.const]
    exact add_nonneg hn (by positivity)

end
end SFM.PriceTransport.Model
