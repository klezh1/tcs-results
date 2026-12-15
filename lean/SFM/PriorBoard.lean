module

public import SFM.PriorBatchClock
public import SFM.RestrictionAuditEpoch
public import SFM.InformationCostStarts

/-!
# The ordinary and restricted phases of a public controller

The first tagged visit measures an epoch. Tags are birth times plus
one, leaving zero free for observations between visits. Temporary
identifications and the retained event are discarded together at
expiration. The past posterior weights always refer to the ordinary
law, even between successive changes to the retained event.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget Movement RestrictionAudit InformationCost
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} {H : Ground n → Type}

abbrev SetAt (n : ℕ) := Finset (Fin n)
abbrev Tag (T : ℕ) := Fin (T+1)

def tag (T t : ℕ) : Tag T := ⟨min (t+1) T, Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem tag_value {t : ℕ} (h : t < T) : (tag T t).val = t+1 := min_eq_left h

inductive Stage (ι : Type) (H : Ground n → Type)
  | openGround (g : Ground n)
  | setup (g : Ground n)
  | work (g : Ground n) (birth : ℕ) (E : Epoch g ι) (data : H g)
  | answer (a : SetAt n)
  | failed

structure Board (T : ℕ) (ι : Type) (H : Ground n → Type) where
  past : Memory ι (Tag T)
  posted : ℝ
  stage : Stage ι H

abbrev Node (T : ℕ) (ι : Type) (H : Ground n → Type) :=
  State ι (SetAt n) (Board T ι H)

def blank (T : ℕ) (ι : Type) (H : Ground n → Type) : Board T ι H :=
  ⟨.empty 0,0,.openGround (.start n)⟩

def write (d : Board T ι H) (mem : Memory ι (Tag T)) := {d with past := mem}

def dimension (u : Node T ι H) : ℕ :=
  match u.data.stage with
  | .openGround g | .setup g | .work g _ _ _ => g.size
  | _ => 0

def tagAt (u : Node T ι H) : Tag T :=
  match u.data.stage with
  | .setup _ => tag T u.data.past.time
  | .work _ b _ _ => tag T b
  | _ => 0

def enabled (u : Node T ι H) : Prop :=
  match u.data.stage with
  | .setup _ | .work .. => True
  | _ => False

def excluded (u : Node T ι H) (i : ι) : Prop :=
  match u.data.stage with
  | .work _ _ E _ => ¬ E.keep i
  | _ => False

theorem enabled_of_excluded (u : Node T ι H) (i : ι) (hx : excluded u i) : enabled u := by
  unfold excluded at hx
  unfold enabled
  cases heq : u.data.stage <;> simp_all

def source (T : ℕ) (ι : Type) (H : Ground n → Type) :
    Source ι (SetAt n) (Board T ι H) (Tag T) where
  past := Board.past
  owner := tagAt
  reject := excluded
  blank := 0

def posted (u : Node T ι H) := u.data.posted

def stopped (u : Node T ι H) : Prop :=
  match u.data.stage with
  | .answer _ | .failed => True
  | _ => False

def output (u : Node T ι H) : SetAt n :=
  match u.data.stage with
  | .answer a => a
  | _ => ∅

def begins (u : Node T ι H) : Prop :=
  match u.data.stage with
  | .setup _ => True
  | _ => False

def billed (u : Node T ι H) : ℝ := flag begins u

/-- Tags used strictly before the present observation cannot name a
new measurement at that observation. -/
def dated (t : ℕ) (u : Node T ι H) : Prop :=
  u.data.past.time = t ∧ (tagAt u).val ≤ t + 1 ∧
    ∀ j < t, (u.data.past.owner j).val ≤ j + 1

theorem dated_blank {Ω : Type} [Fintype ι] (π : Kernels.Law Ω ι) :
    dated 0 (State.initial π (blank T ι H)) :=
  ⟨rfl,Nat.zero_le _,fun _ h => (Nat.not_lt_zero _ h).elim⟩

theorem bill_unique {t : ℕ} (ht : t < T) (u : Node T ι H) (hd : dated t u)
    (hp : 0 < billed u) :
    billed u ≤ 1 ∧ enabled u ∧ ∀ j < t, ((source T ι H).now u).owner j ≠ tagAt u := by
  have hb : begins u := by
    by_contra hf
    simp [billed,flag,hf] at hp
  have he : enabled u ∧ (tagAt u).val = t + 1 := by
    unfold enabled tagAt
    unfold begins at hb
    cases heq : u.data.stage <;> simp_all [hd.1,tag_value ht]
  refine ⟨by simp [billed,flag,hb],he.1,?_⟩
  intro j hj h
  have hh : ((source T ι H).now u).owner j = u.data.past.owner j := by
    simp [source,Source.now,Memory.put,hd.1,hj]
  rw [hh] at h
  have hb' := hd.2.2 j hj
  rw [h,he.2] at hb'
  omega

end
end SFM.Prior.Control
