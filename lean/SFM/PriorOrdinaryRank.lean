module

public import SFM.PriorBoardPolicy

/-!
# Administrative rank before and between measurements

The open-ground rank first counts permanent representatives, then the
unused registrations of the guard graphs. The setup tick has rank zero
and prepays an epoch. During an epoch an internal rank is reserved for
conditional clean-up. Relinquishing the epoch always drops the rank.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget Movement RestrictionAudit InformationCost
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} {H : Ground n → Type}

variable {I J B : Type} [Fintype ι] [Fintype B]
    {M : Kernels.Menu (SetAt n) I J}

variable {s : Scale} {π : Input n ι} {u : Node T ι H} {A : Review T ι H}
    {q : Proposal T ι B H M}

structure Task (T : ℕ) (ι : Type) (H : Ground n → Type) where
  hn : 2 ≤ n
  key : Node T ι H → ℕ
  record : Node T ι H → Prop

namespace Task

variable (D : Task T ι H) (s : Scale) (π : Input n ι)

def survey (u : Node T ι H) :=
  Guard.rank (bits (target π)) Sum.inl s n (source T ι H) u

def flags (u : Node T ι H) :=
  Guard.active (bits (target π)) Sum.inl s n (source T ι H) u

def openRank (u : Node T ι H) (g : Ground n) := g.size * n^12 + survey s π u + 1

def rating (u : Node T ι H) :=
  match u.data.stage with
  | .openGround g => openRank s π u g
  | .work .. => n^16 + min (n^20) (D.key u)
  | _ => 0

def stable (u : Node T ι H) (g : Ground n) := 0 < g.size ∧ ¬flags s π u ∧
  ∀ hu : u.positive, g.Separated (distance (u.rows hu) (target π)) (s.p (-32000032))

def review : Review T ι H where
  hn := D.hn
  rank := D.rating s π
  extra u := match u.data.stage with
    | .setup g => stable s π u g
    | .work .. => D.record u
    | _ => True

variable {D s π} {g g' : Ground n} {v : Node T ι H}

theorem below (hn : 2 ≤ n) :
    openRank s π u g < (g.size + 1) * n^12 := by
  have ha : survey s π u ≤ n^10 + 1 := Guard.rank_le _ _ _ _ _ _
  have hb : 1 ≤ n^10 := one_le_pow₀ (by omega)
  have hc : 4 * n^10 ≤ n^12 := by
    rw [show 12 = 2 + 10 by rfl, pow_add]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  unfold openRank
  rw [Nat.add_mul,one_mul]
  omega

theorem open_lt (hn : 2 ≤ n) : openRank s π u g < n^16 := by
  have h : g.size + 1 ≤ n^4 := by
    exact (show g.size + 1 ≤ n^2 by nlinarith [g.size_le]).trans
      (Nat.pow_le_pow_right (by omega) (by decide))
  exact (below hn).trans_le ((Nat.mul_le_mul_right _ h).trans_eq (by rw [← pow_add]))

theorem limit (D : Task T ι H) (s : Scale) (π : Input n ι) (u : Node T ι H) :
    (D.review s π).rank u ≤ n^30 := by
  have hn := D.hn
  have hh : n^16 ≤ n^20 := Nat.pow_le_pow_right (by omega) (by decide)
  have hm : 2 * n^20 ≤ n^30 := by
    rw [show 30 = 10 + 20 by rfl, pow_add]
    exact Nat.mul_le_mul_right _ (hn.trans (Nat.le_self_pow (by decide) _))
  change D.rating s π u ≤ _
  unfold rating
  cases u.data.stage with
  | openGround g => exact (open_lt hn).le.trans (by omega)
  | work =>
    change n^16 + min (n^20) (D.key u) ≤ _
    omega
  | _ => exact Nat.zero_le _

theorem merge (D : Task T ι H) (h : u.data.stage = .openGround g)
    (h' : v.data.stage = .openGround g') (hg : g'.size < g.size) :
    (D.review s π).rank v < (D.review s π).rank u := by
  change D.rating s π v < D.rating s π u
  rw [rating,rating,h,h']
  exact (below D.hn).trans_le
    ((Nat.mul_le_mul_right _ hg).trans (Nat.le_add_right _ _ |>.trans (Nat.le_succ _)))

theorem leave (D : Task T ι H) {b : ℕ} {E : Epoch g ι} {a : H g}
    (h : u.data.stage = .work g b E a) (h' : v.data.stage = .openGround g') :
    (D.review s π).rank v < (D.review s π).rank u := by
  change D.rating s π v < D.rating s π u
  rw [rating,rating,h,h']
  exact (open_lt D.hn).trans_le (Nat.le_add_right _ _)

theorem start (D : Task T ι H) (h : u.data.stage = .openGround g)
    (h' : v.data.stage = .setup g) :
    (D.review s π).rank v < (D.review s π).rank u := by
  change D.rating s π v < D.rating s π u
  rw [rating,rating,h,h']
  exact Nat.succ_pos _

theorem advance (D : Task T ι H) {b : ℕ} {E E' : Epoch g ι} {a a' : H g}
    (h : u.data.stage = .work g b E a) (h' : v.data.stage = .work g b E' a')
    (hs : D.key v < D.key u) (hk : D.key u ≤ n^20) :
    (D.review s π).rank v < (D.review s π).rank u := by
  change D.rating s π v < D.rating s π u
  simp only [rating,h,h',min_eq_right hk,min_eq_right (hs.le.trans hk)]
  omega

end Task
end
end SFM.Prior.Control
