module

public import SFM.SlabLocalLotteryPath
public import SFM.RelativeGainUniversal

/-!
# Common payload and signs on a completed lottery

Every supported word determines a single public draw, the resulting
post-query history and the final signs shared by its positive rows.
This statement also covers a zero-length address list.
-/

@[expose] public section
namespace SFM.SlabLocal.Lottery
open Finset Prior InformationCost
open scoped Classical
noncomputable section

variable {X : Type*} {μ : SlabSlack.Law X} {K : ℕ}
    {Ω Code Q A R Y ι σ α : Type} {S : List Q → Type}
    (P : Kernels.Problem Ω Code Q A R Y S) (x : ι → Ω)
    (L : FiniteMenu.Lottery μ K) (ask : X → List Q) (q : ℕ)
    (r : R) (y : Y) (check : Fin K → R → ι → Prop)
    (close : Fin K → R → σ) (backup : σ)

variable (S) in
def batch : Plan ι Q R Y (Fin K) σ (Local K Q R) S where
  remaining := q+1
  pilot := machine S L ask r y check
  localState := none
  close _ v := match v.data with
    | some (i,_,z) => close i z
    | none => backup

variable (S) in
def stage := (batch S L ask q r y check close backup).universal

variable (S) in
@[simp] theorem length : (stage S L ask q r y check close backup).length = q+2 := rfl

local notation "m₀" => (machine S L ask r y check)
local notation "p₀" => (batch S L ask q r y check close backup)

theorem first (h : List Q) (e : Letter R (Fin K)) (l : List (Letter R (Fin K))) (j : ι)
    (hp : 0 < (m₀).likelihood P x none h j (e :: l)) :
    ∃ i, e = .inr (.inr i) ∧ 0 < L.law.p i := by
  rw [Machine.likelihood] at hp
  have ha := pos_of_mul_pos_left hp ((m₀).likelihood_nonneg _ _ _ _ _ _)
  rcases e with z | b | i
  · exact (lt_irrefl (0:ℝ) ha).elim
  · exact (lt_irrefl (0:ℝ) ha).elim
  · exact ⟨i,rfl,ha⟩

variable (hq : ∀ z ∈ μ.support, (ask z).length = q)
include hq

theorem results (h : List Q) (i : Fin K) (j : ι) (hr : r = PolicyTrace.reply P (x j) h)
    (l : List (Letter R (Fin K))) (hl : l.length = q+1)
    (hp : 0 < (m₀).likelihood P x none h j (.inr (.inr i) :: l)) :
    let w := (.inr (.inr i) :: l : List (Letter R (Fin K)))
    let g := Repair.post (ask (L.decode i)) h
    let v := PolicyTrace.reply P (x j) g
    (m₀).finish none h w = (some (i,[],v),g) ∧
      ((m₀).passes none h w ↔ check i v j) ∧ (m₀).calls none h w = q := by
  rw [Machine.likelihood] at hp
  have ht : 0 < (m₀).likelihood P x (some (i,ask (L.decode i),r)) h j l :=
    pos_of_mul_pos_right hp (L.law.nonneg i)
  have hk := hq _ (L.decode_mem i)
  have he : r = PolicyTrace.reply P (x j) h := hr
  subst r
  obtain ⟨hf,hc,hd⟩ := path P x L ask _ y check i j _ h l (by rw [hk]; exact hl) ht
  exact ⟨hf,⟨fun ok => hc.mp ok.2,fun ok => ⟨rfl,hc.mpr ok⟩⟩,
    (Nat.zero_add _).trans (hd.trans hk)⟩

variable [Fintype ι] (u : State ι Q α) (hu : u.positive)
    (hr : ∀ j, 0 < u.weight j → r = PolicyTrace.reply P (x j) u.paid)

include hu hr in
theorem completed (l : List (Letter R (Fin K))) (hl : l.length = q+2)
    (hp : ((stage S L ask q r y check close backup).finish P x u l).positive) :
    let p := stage S L ask q r y check close backup
    let v := p.finish P x u l
    ∃ i r', 0 < L.law.p i ∧ v.data = close i r' ∧
      v.paid = Repair.post (ask (L.decode i)) u.paid ∧ p.calls u l = q ∧
      ∀ j, 0 < v.weight j → r' = PolicyTrace.reply P (x j) v.paid ∧
        (p.passes u l ↔ check i r' j) := by
  simp only [stage,Plan.universal_finish,Plan.universal_passes,Plan.universal_calls] at hp ⊢
  rcases l with _ | ⟨e,l⟩
  · simp at hl
  have hl' : l.length = q+1 := Nat.succ.inj hl
  have pos (j : ι) (hj : 0 < ((p₀).finish P x u (e::l)).weight j) :
      0 < u.weight j ∧ 0 < (m₀).likelihood P x none u.paid j (e::l) :=
    ⟨pos_of_mul_pos_left hj ((m₀).likelihood_nonneg P x none u.paid j (e::l)),
      pos_of_mul_pos_right hj (hu.1 j)⟩
  obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero hp.2.ne'
  obtain ⟨hw,hj'⟩ := pos j ((hp.1 j).lt_of_ne hj.symm)
  obtain ⟨i,rfl,hi⟩ := first P x L ask r y check _ _ _ _ hj'
  let g := Repair.post (ask (L.decode i)) u.paid
  obtain ⟨hf,_,hc⟩ := results P x L ask q r y check hq _ i j (hr _ hw) _ hl' hj'
  refine ⟨i,PolicyTrace.reply P (x j) g,hi,?_,congrArg Prod.snd hf,hc,?_⟩
  · change (match ((m₀).finish none u.paid (.inr (.inr i)::l)).1 with
      | some (k,_,z) => close k z
      | none => backup) = _
    rw [hf]
  · intro k hk
    obtain ⟨hw',hk'⟩ := pos k hk
    obtain ⟨hf',hc',_⟩ := results P x L ask q r y check hq _ i k (hr _ hw') _ hl' hk'
    have he : PolicyTrace.reply P (x j) g = PolicyTrace.reply P (x k) g :=
      congrArg Prod.snd (congrArg Prod.snd (Option.some.inj (congrArg Prod.fst (hf.symm.trans hf'))))
    have he' : ((p₀).finish P x u (.inr (.inr i)::l)).paid = g := congrArg Prod.snd hf
    rw [he',he]
    exact ⟨rfl,hc'⟩

end
end SFM.SlabLocal.Lottery
