module

public import SFM.PriorPriceMotion
public import SFM.RestrictionAuditSetupVisit

/-!
# The first bank and subsequent resets

At the first installation the current watch supplies both models.
At a later reset the price attached to the previous watch identifies
the original bank. Its accuracy is needed only on the positive rows
that remain eligible. The newly issued stamp retains that guarantee.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Scale}
  {G : Grid s n} {C : Ground n → Type} {g : Ground n}

variable {M : FiniteMenu.Global n} {π : Input n ι} {b t : ℕ}
    {E E' : Epoch g ι} {f d : File s G ι C g} {B : Type} [Fintype B]
    {u v : Desk T G ι C} {hu : u.positive} {hn : 2 ≤ n}

variable {L : Inventory T G ι C}
    {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}

open CenterUpdate.Host.Epoch (mesh)

variable {X : ι → SetAt n} {A W Y Z : MemoryAt s G ι g} {h : Large s n}

namespace Station

variable (R : Station L M π hn t u hu b E f K)
    (P : MemoryAt.View (target π) b (moment u hu E f) (moment u hu E f))
    (h : Large s n)

open PriceTransport

theorem tariff_bank {W : MemoryAt s G ι g} (P : MemoryAt.View (target π) b W W)
    (D : MemoryAt.View (target π) b Y Y)
    (l : List (SetAt n)) (a : (D.board h).Bank (mesh s)) :
    (P.tariff D h).Stored l a ↔
      (D.board h).initialBook (mesh s) ⊆ l.toFinset ∧
      (D.board h).Banked (mesh s) (Threshold.levels n) 16 (Threshold.rounds n) l a :=
  ⟨fun t => ⟨t.physical,t.bank⟩,fun t => ⟨t.1,t.2⟩⟩

theorem tariff_safe {W : MemoryAt s G ι g} (P : MemoryAt.View (target π) b W W)
    (D : MemoryAt.View (target π) b Y Y)
    (x : MeasuredSample.Table (Fin n)) (a : (D.board h).Bank (mesh s)) :
    (P.tariff D h).Accurate x a ↔
      (D.board h).Accurate (mesh s) (Threshold.levels n) x a := Iff.rfl

include R in
theorem bank (hp : (pricePart T G C M π h).paid u b E f) :
    ∃ (Y : MemoryAt s G ι g) (D : MemoryAt.View (target π) b Y Y)
      (a : Option ((D.board h).Bank (mesh s))),
      Y.base.μ = (moment u hu E f).base.μ ∧ Y.marks (target π) b ⊆ (moment u hu E f).marks (target π) b ∧
      (a = none → f.cache = none) ∧
      (P.tariff D h).paidBefore u.paid a ∧
      ∀ i, 0 < u.weight i → E.keep i → (P.tariff D h).accurateBefore (π.sample i).val a := by
  cases hw : f.registers.watch with
  | none =>
    refine ⟨(moment u hu E f),P,none,rfl,Subset.refl _,fun _ => R.work.watch.mpr hw,?_,?_⟩
    · trivial
    · exact fun _ _ _ => trivial
  | some W =>
    obtain ⟨p,hp⟩ := hp W hw
    have hh := R.discount p hw
    refine ⟨p.base,p.start,some p.ticket,hh.1,hh.2,(fun e => nomatch e),?_,?_⟩
    · exact (tariff_bank (h:=h) P p.start u.paid p.ticket).mpr
        ((tariff_bank (h:=h) p.last p.start u.paid p.ticket).mp hp.ready.stored)
    · exact fun i hi he => (tariff_safe (h:=h) P p.start (π.sample i).val p.ticket).mpr
        ((tariff_safe (h:=h) p.last p.start (π.sample i).val p.ticket).mp (hp.safe i hi he).bank)

open PriceTransport.Model (Visit)

theorem book {D : MemoryAt.View (target π) b Y Y}
    (he : Y.base.μ = (moment u hu E f).base.μ) (hz : Y.marks (target π) b ⊆ (moment u hu E f).marks (target π) b)
    (hv : (P.tariff D h).Valid)
    {l : Finset (SetAt n)} {z : Visit.Output (Fin n) × Kernels.Form (SetAt n)}
    (hr : (P.tariff D h).Receipt l M v.paid z)
    (hs : ∀ i, 0 < v.weight i →
      (E.keep i → (P.tariff D h).Good (π.sample i).val ((P.tariff D h).record z.1.1) z.1.2) ∧
      z.2.eval (π.sample i).val = z.1.2.cost (π.sample i).val)
    (hw : d.registers.watch = some (moment u hu E f)) : (pricePart T G C M π h).paid v b E d := by
  intro W hW
  cases Option.some.inj (hw.symm.trans hW)
  let p : Price M π h b (moment u hu E f) := ⟨Y,D,P,he,hz,z.1.1,z.1.2,z.2,hr.form⟩
  exact ⟨p,hv,hr.ready,hr.available,fun i hi => (hs i hi).1,fun i hi => (hs i hi).2⟩

end Station

end
end SFM.Prior.Control
