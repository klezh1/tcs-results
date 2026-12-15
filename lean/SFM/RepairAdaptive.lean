module

public import SFM.RepairRecord

/-!
# Adaptive maintenance on a changing mesh

A stored record consists of public data plus a finite list of addresses
that its later use may require. Its analytical guarantee can depend on
the true input. An unchanged record gives the same guarantee in the
enlarged history, with all the required addresses still paid.

The policy constructed below runs only the affected builders. A failed
builder is counted even when the failure would be masked by a later
query or discarded by the next reset.
-/

@[expose] public section
namespace SFM.Repair

open Finset Kernels PolicyTrace MeasuredSample
open scoped Classical
noncomputable section

variable {Q R Ω Code A ι B D : Type} {S : List Q → Type} {q b : ℕ}

/-- The analytical certificate and the physical rights to later probes
are distinct requirements. Indices outside J are unallocated. -/
def ready (J : Finset ι) (check : ι → D → B → Prop) (needs : ι → D → B → Finset Q)
    (x : ι → D) (i : ι) (h : List Q) (v : B) : Prop :=
  i ∈ J → check i (x i) v ∧ ∀ a ∈ needs i (x i) v, a ∈ h

theorem ready_persistent (J : Finset ι) (check : ι → D → B → Prop)
    (needs : ι → D → B → Finset Q) (x : ι → D) :
    Persistent (ready J check needs x) := by
  intro i h k z hk hz hi
  exact ⟨(hz hi).1, fun a ha => hk ((hz hi).2 a ha)⟩

variable [DecidableEq ι]

/-- The complete acquisition policy. The caller can choose coarser
bounds than the exact query and signal counts, for example a single
budget shared across all positive paths of a finite-prior analysis. -/
theorem refresh {ε : ℝ} (hε : 0 ≤ ε) (build : Builder ι Q R B S q b)
    (P : Problem Ω Code Q A R (ι → B) S) (w : Ω) (J dirty : Finset ι)
    (x y : ι → D) (check : ι → D → B → Prop) (needs : ι → D → B → Finset Q)
    (hstable : ∀ i ∈ J, i ∉ dirty → x i = y i)
    (h : List Q) (old : ι → B)
    (hcache : ∀ i, ready J check needs x i h (old i))
    (hf : ∀ i ∈ dirty, ∀ k, h ⊆ k → risk build P w (ready J check needs y) i k ≤ ε)
    {d H N : ℕ} (hd : q * dirty.card ≤ d) (hb : b * dirty.card ≤ H) (hn : dirty.card ≤ N) :
    (trial P w (widen (rebuild build dirty.toList h old)
      (show q * dirty.toList.length ≤ d by simpa only [length_toList] using hd)
      (show b * dirty.toList.length ≤ H by simpa only [length_toList] using hb))).mean
       (bad (ready J check needs y) h) ≤ (N : ℝ) * ε := by
  rw [trial_widen]
  have hc (i : ι) (hi : i ∉ dirty.toList) : ready J check needs y i h (old i) := by
    intro hj
    rw [← hstable i hj (fun hd' => hi (mem_toList.mpr hd'))]
    exact hcache i hj
  have hf' (i : ι) (hi : i ∈ dirty.toList) (k : List Q) (hk : h ⊆ k) :
      risk build P w (ready J check needs y) i k ≤ ε := hf i (mem_toList.mp hi) k hk
  refine (rebuild_error build P w hε _ (ready_persistent J check needs y)
    dirty.toList h old hc hf').trans ?_
  rw [length_toList]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hε

variable {α K η : Type}

def windows (h r top : ℕ) (x : Layout α K) := fun j => view top (window h r j) x

/-- Both the cells and the complete original prefixes are compared with
the installation. The policy is chosen from the geometry and the builders
alone, with the input quantified *after* this choice. -/
theorem refresh_windows {ε : ℝ} (hε : 0 ≤ ε) (build : Builder ℕ Q R B S q b)
    (P : Problem Ω Code Q A R (ℕ → B) S) {J : Finset ℕ} {x y : Layout α K} {Z : Finset α}
    {h r top M L : ℕ} (hh : 0 < h) (hr : r ≤ h) (hq : q ≤ h * M) (hx : FixedOff x y Z)
    (ht : ∀ j ∈ J, (window h r j).lo ≤ top)
    (C : Finset η) (a c : η → ℕ)
    (hc : trace x y Z ⊆ C.biUnion fun i => segment (a i) (c i))
    (hl : ∀ i ∈ C, displacement (a i) (c i) ≤ L)
    (history : List Q) (old : ℕ → B) :
    ∃ p : Policy Q R (ℕ → B) S history (C.card * (L + 5 * h) * M)
        (b * (C.card * (L + 5 * h))),
      ∀ (w : Ω) (check : ℕ → (α → Entry K) → B → Prop)
        (needs : ℕ → (α → Entry K) → B → Finset Q),
      (∀ j, ready J check needs (windows h r top x) j history (old j)) →
      (∀ j ∈ affected J h r (C.biUnion fun i => segment (a i) (c i)),
        ∀ k, history ⊆ k → risk build P w (ready J check needs (windows h r top y)) j k ≤ ε) →
      (trial P w p).mean (bad (ready J check needs (windows h r top y)) history) ≤
        ((C.card * (L + 5 * h) : ℕ) : ℝ) * ε := by
  let dirty := affected J h r (C.biUnion fun i => segment (a i) (c i))
  have hn₀ : dirty.card * h ≤ C.card * (L + 5 * h) := width_cover_le J hh hr C a c hl
  have hn : dirty.card ≤ C.card * (L + 5 * h) :=
    (Nat.le_mul_of_pos_right _ hh).trans hn₀
  have hd : q * dirty.card ≤ C.card * (L + 5 * h) * M := by
    refine (Nat.mul_le_mul_right _ hq).trans ?_
    rw [show h * M * dirty.card = dirty.card * h * M by ring]
    exact Nat.mul_le_mul_right _ hn₀
  have hb := Nat.mul_le_mul_left b hn
  refine ⟨widen (rebuild build dirty.toList history old)
    (by simpa only [length_toList] using hd) (by simpa only [length_toList] using hb), ?_⟩
  intro w check needs hcache hf
  exact refresh hε build P w J dirty (windows h r top x) (windows h r top y) check needs
    (clean_windows hx ht hc) history old hcache hf hd hb hn

end
end SFM.Repair
