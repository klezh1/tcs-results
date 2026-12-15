module

public import SFM.MeasuredSampleAtlas
public import SFM.RepairModelCost

/-!
# Installing and repairing a bank of physical price samplers

Every realized interior name gets one calibration for each occupied
count. When a later visit uses a fresh quotient and phase, each clean
interior bin borrows the record identified by its snapshot. The paid
terms count only the remaining bins. A bad old bank is charged once,
at installation, by making the repair guarantee conditional on its
accuracy.
-/

@[expose] public section
namespace SFM.PriceTransport.Model

open Finset MeasuredSample MeasuredSample.Mesh MeasuredSample.Mesh.Bin
open Repair Repair.Phases Repair.Phases.Scores
open scoped Classical
noncomputable section

variable {α β γ ι κ Z : Type} [Fintype α] [Fintype β] [Fintype ι] [Fintype κ] [Fintype Z]
    [DecidableEq α] [DecidableEq β] [DecidableEq ι] [DecidableEq κ] [LinearOrder γ]
    (A : Model α β γ ι Z) {B : Model α β γ κ Z}
    {n m L J R k D : ℕ} {h l : History β} {U : Finset α} {θ C : ℝ}

abbrev archiveType (n : ℕ) (x : Atlas.Index (A.front n)) :=
  A.localType n (Atlas.phase (A.front n) x) (Atlas.raw (A.front n) x)

def archive (n : ℕ) (x : Atlas.Index (A.front n)) :=
  (A.rows n (Atlas.phase (A.front n) x)).row (Atlas.raw (A.front n) x)

abbrev Book (n : ℕ) := Cache.Book (A.archiveType n)
def Stores (n L R k : ℕ) := Cache.Stored (A.archive n) L R k
def Calibrated (n L : ℕ) := Cache.Correct (A.archive n) L

theorem archive_size (n : ℕ) :
    Fintype.card (Atlas.Index (A.front n)) ≤ (Bins.catalogue (A.before n)).card := by
  rw [Fintype.card_coe]
  exact card_le_card (filter_subset _ _)

theorem installAtlas (u : Rate ι m L J C) (hR : 16 ≤ R) (hk : (L : ℝ)*C ≤ k) :
    ∃ v, Timed h ((Bins.catalogue (A.before n)).card * maxSetup L R k (Rows.cardinal Z))
      ((Bins.catalogue (A.before n)).card * maxSetupBits m L R k (Rows.cardinal Z))
      (Ticket (A.Stores n L R k)) v ∧
      ∀ f, IsSubmodular f → v f (miss (A.Calibrated n L f)) ≤
        (Bins.catalogue (A.before n)).card * (Rows.cardinal Z * (m : ℝ)^(-C)) := by
  have hr (x) : Rate (A.archiveType n x) m L J C :=
    { u with size := (Nat.succ_le_succ (Fintype.card_le_of_embedding
        (A.embed n (Atlas.phase (A.front n) x) (Atlas.raw (A.front n) x)))).trans u.size }
  have hc (x) : (MeasuredSample.Mesh.occupied (A.archive n x).key).card ≤ Rows.cardinal Z :=
    scores_occupied (A.bins n (Atlas.phase (A.front n) x) (Atlas.raw (A.front n) x))
      (A.balanced n) (Atlas.interior (A.front n) x).1 (Atlas.interior (A.front n) x).2.1
  obtain ⟨v,hv,ha⟩ := Cache.install (h := h) (p := A.archive n) hr hc hR hk
  exact ⟨v,hv.mono (Nat.mul_le_mul_right _ (A.archive_size n))
    (Nat.mul_le_mul_right _ (A.archive_size n)), fun f hf =>
      (ha f hf).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (A.archive_size n))
        (by positivity))⟩

variable {A}

theorem Stores.mono {a : A.Book n} (hs : A.Stores n L R k h a) (hl : h ⊆ l) :
    A.Stores n L R k l a :=
  Cache.Stored.mono hs hl

omit [Fintype β] in
private theorem same {c : Front α κ Z} {d : Front α ι Z}
    {proj proj' : Finset α → Finset β}
    (hpj : ∀ f, IsSubmodular f → IsSubmodular (f ∘ proj))
    (hpj' : ∀ f, IsSubmodular f → IsSubmodular (f ∘ proj'))
    {p p' : α ↪ γ} {ρ ρ' : ℕ → ℝ} {w : ℝ} {η : ℝ} {b b' : ℕ}
    (hp : p = p') (hj : proj = proj') (hr : ρ = ρ')
    (hc : c.Interior η b) (hd : d.Interior θ b')
    (hn : c.name η b = d.name θ b')
    (hg : ∀ a, inside ((c.name η b).2 a) → c.g a = d.g a) :
    Refresh.Unchanged (c.bin η b hpj p ρ w targetOrder)
      (d.bin θ b' hpj' p' ρ' w targetOrder) := by
  subst p' proj' ρ'
  exact Front.unchanged hpj p ρ w targetOrder hc hd hn hg

theorem Changes.matches (hm : B.Changes A U D)
    (hl : 0 ≤ θ) (hu : θ ≤ 1) {b : ℕ} (hb : b ∈ (A.rows n θ).names)
    (hd : b ∉ Atlas.dirty (B.front n) (A.front n) U θ) :
    ∃ x, Refresh.Unchanged (B.archive n x) ((A.rows n θ).row b) := by
  obtain ⟨hi,x,hn,hg⟩ := Atlas.retained (B.front n) (A.front n)
    (hm.stable n) hm.top hm.key hl hu hb hd
  exact ⟨x, same B.sub A.sub (c := B.front n) (d := A.front n)
    (w := Mesh.scale n) hm.priority hm.proj hm.radius (Atlas.interior (B.front n) x) hi hn hg⟩

theorem dirty_le (B : Model α β γ κ Z) (A : Model α β γ ι Z)
    (n : ℕ) (θ : ℝ) (U : Finset α) :
    (Atlas.dirty (B.front n) (A.front n) U θ).card ≤ (B.traces A U n θ).card :=
  card_le_card_of_injOn (fun b => b + (A.before n).shift .bin θ)
    (fun _ hb => (mem_filter.mp hb).2)
    (fun _ _ _ _ he => Nat.add_right_cancel he)

theorem Changes.refreshAtlas (hm : B.Changes A U D) (hl : 0 ≤ θ) (hu : θ ≤ 1)
    {a : B.Book n} (hs : B.Stores n L R k h a)
    (u : Rate ι m L J C) (hR : 16 ≤ R) (hk : (L : ℝ)*C ≤ k) :
    ∃ v, Timed h ((B.traces A U n θ).card * maxSetup L R k (Rows.cardinal Z))
      ((B.traces A U n θ).card * maxSetupBits m L R k (Rows.cardinal Z))
      (Ticket ((A.rows n θ).Stored L R k)) v ∧
      ∀ f, IsSubmodular f →
        v f (miss (fun y => B.Calibrated n L f a → (A.rows n θ).Correct L f y)) ≤
          (B.traces A U n θ).card * (Rows.cardinal Z * (m : ℝ)^(-C)) :=
  Cache.Stored.refresh (p := B.archive n) (q := (A.rows n θ).row) hs
    ((A.rows n θ).rate u) ((A.rows n θ).count_bound (A.balanced n) hl hu)
    hR hk (fun _ => hm.matches hl hu) (dirty_le B A n θ U)

end
end SFM.PriceTransport.Model
