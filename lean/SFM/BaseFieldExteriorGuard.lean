module

public import SFM.FiniteMenuGuard
public import SFM.CenterUpdateSliceOrdinal

/-!
# The coarse sparse safety names at quiet visits

The active alphabet is a subtype of the family of physical parts.
Both that family and every individual part agree on a fixed-watch
transition. Consequently the possibly arbitrary coding chosen for
the entire alphabet agrees as well.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Projection.SameStrip
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch
open Sparse.Parity InformationCost
open scoped Classical
noncomputable section

private theorem names_equal {α B : Type} {S T : Finset α} {x : ↥S} {y : ↥T}
    {s : Budget.Scale} {r r' a a' u u' : ℝ} (N : ℕ) (δ : ℝ)
    (q : ↥S → ℝ) (q' : ↥T → ℝ) (t : Option B)
    (h : S = T) (hx : x.val = y.val) (hr : r = r') (ha : a = a')
    (hu : u = u') (hq : q x = q' y) :
    Sparse.Board.names s r N a δ u q t x = Sparse.Board.names s r' N a' δ u' q' t y := by
  subst T r' a' u'
  obtain rfl := Subtype.ext hx
  unfold Sparse.Board.names Sparse.Safe.fields Sparse.Safe.bump
  rw [hq]

variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Budget.Scale} {n m d : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T T' : E.Row}
    {Z Z' : Finset (Index m)}
    {W : E.Watch R T Z} {Y : E.Watch R T' Z'}
    {g g' : Ground m} {J : Projection W g} {J' : Projection Y g'}
    {k k' : E.SlotIndex} {D : Design W.current k n d} {D' : Design Y.current k' n d}
    {j : Design.Entries (Index m) E.SlotIndex n} {i : D.Groups j} {i' : D'.Groups j}
    {w : Rows (n^2)} (p : SameStrip J J' D D' j i i' w) (h : Large s n)

local notation "H₀" => Design.height D j i
local notation "x₀" => number (Prod.snd i) w


local notation "H₁" => Design.height D' j i'
local notation "x₁" => number (Prod.snd i') w

theorem quiet_alphabet {J' : Projection Y g} (hZ : Z = Z') (hp : W.position = Y.position) :
    univ.image J.active.part = univ.image J'.active.part ∧
    ∀ v : J.active.Index, v.val = (atomEquiv J J' hZ hp v).val := by
  let e := atomEquiv J J' hZ hp
  have he (x : Fin g.size) : e (J.active.atom x) = J'.active.atom x :=
    apply_atomEquiv J J' hZ hp (g.valid x) (g.valid x)
  have hm (a : J.active.Index) : a.val = (e a).val := by
    change J.active.members a = J'.active.members (e a)
    ext x
    rw [J.active.mem_atom,J'.active.mem_atom,← he x,e.injective.eq_iff]
  have ha : J.active.part = J'.active.part := by
    funext x
    have heq := hm (J.active.atom x)
    rw [he x] at heq
    exact heq
  exact ⟨by rw [ha],hm⟩

theorem quiet_names {J' : Projection Y g} (p : SameStrip J J' D D' j i i' w)
    (hZ : Z = Z') (hp : W.position = Y.position)
    (a : Region H₀ i.2 w J.active.layout.q) (t : Bit n m) (b : ℕ) :
    Sparse.Board.names s H₀ (24*n^2*b) (Sparse.origin (n^2) H₀) (meshSize d / b) (H₀ / b)
      J.active.layout.q t a =
    Sparse.Board.names s H₁ (24*n^2*b) (Sparse.origin (n^2) H₁) (meshSize d / b) (H₁ / b)
      J'.active.layout.q t (p.labels a) := by
  obtain ⟨hs,hm⟩ := quiet_alphabet (J:=J) (J':=J') hZ hp
  let e := atomEquiv J J' hZ hp
  have hid : e a = (p.labels a).val := by
    apply J'.delegate.injective
    rw [p.labels_val]
    exact (delegate_identity J J' hZ hp rfl a.val).symm.trans (p.band.clean.delegate_eq a)
  have hx : a.val.val = (p.labels a).val.val := (hm a).trans (congrArg Subtype.val hid)
  exact names_equal (s := s) (x := a.val) (y := (p.labels a).val)
    (24*n^2*b) (meshSize d / b) J.active.layout.q J'.active.layout.q t hs hx p.height
    (congrArg (Sparse.origin (n^2)) p.height) (congrArg (fun x => x / (b:ℝ)) p.height) (p.q a)

theorem quiet_signal {J' : Projection Y g} (p : SameStrip J J' D D' j i i' w)
    (hZ : Z = Z') (hp : W.position = Y.position) (b : ℕ)
    (v : Fin (windowNames J H₀ x₀).length) (t : Bit n m) :
    signal J d b H₀ x₀ v t = signal J' d b H₁ x₁ (Fin.cast p.size v) t := by
  let u := D'.height j i'
  let name := Sparse.Board.names s u (24*n^2*b) (Sparse.origin (n^2) u)
    (meshSize d / b) (u / b) J'.active.layout.q t
  exact (p.quiet_names hZ hp (windowIso J H₀ x₀ v) t b).trans
    (congrArg (fun a : Region H₁ i'.2 w J'.active.layout.q => name a.val) (p.labels_ordinal v))

theorem guard_quiet (hZ : Z = Z') (hp : W.position = Y.position) (hg : g = g') :
    p.Guard h := by
  subst g'
  exact p.quiet_signal hZ hp h.split_rate.choose

end
end SFM.LiveProgress.Reset.Projection.SameStrip
