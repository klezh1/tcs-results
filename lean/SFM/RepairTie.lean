module

public import SFM.RepairFringe
public import SFM.MeasuredSampleMapped
public import SFM.MeasuredSampleEndpoint
public import SFM.PriceTransportProjection
public import SFM.PriceTransportOwner

/-!
# Tie-local records with a stable binary code

Binary code bits in an exact tie must not depend on representatives
elsewhere in the same bin. Use one local representative per signature.
The signed endpoint is sent to the current global representative after
drawing. Only the original source order is used by the paid addresses.
The padded table ignores all exterior labels and all but one index per
current atom, without altering the physical expansion of an order.
-/

@[expose] public section
namespace SFM.Repair.Tie

open Finset MeasuredSample Phases.Scores
open scoped Classical
noncomputable section

variable {α β γ Z δ : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  [LinearOrder γ] [LinearOrder δ]
  (e : α ↪ γ) (g : α → α) (v : Snapshot α Z) (proj : Finset α → Finset β)

def domain (v : Snapshot α Z) := univ.filter fun i => inside (v i)

def sig (v : Snapshot α Z) (i : α) : Signs Z → ℕ :=
  match v i with
  | .inside _ k => k.2
  | _ => fun _ => 0

def tag (v : Snapshot α Z) (i : α) := (inside (v i), sig v i)

def proxy (e : α ↪ γ) (v : Snapshot α Z) (i : α) : Option α :=
  if inside (v i) then some (PriceTransport.Mesh.least e _ (PriceTransport.Mesh.full (tag v) i))
  else none

omit [Fintype α] [DecidableEq α] in
theorem mem_tag {i j : α} (h : tag v i = tag v j) : inside (v i) = inside (v j) :=
  congrArg Prod.fst h

omit [DecidableEq α] in
theorem proxy_eq {i j : α} (h : tag v i = tag v j) : proxy e v i = proxy e v j := by
  have hs : PriceTransport.Mesh.fibre (tag v) i = PriceTransport.Mesh.fibre (tag v) j := by
    ext a
    simp only [PriceTransport.Mesh.mem_fibre, h]
  simp only [proxy, mem_tag v h, hs]

omit [DecidableEq α] in
theorem proxy_mem {i j : α} (h : proxy e v i = some j) :
    inside (v i) ∧ tag v j = tag v i := by
  rw [proxy] at h
  split at h
  · obtain rfl := Option.some.inj h
    exact ⟨by assumption, (PriceTransport.Mesh.mem_fibre _ _ _).mp
      (Classical.choose_spec (exists_min_image _ e (PriceTransport.Mesh.full (tag v) i))).1⟩
  · contradiction

def selection (g : α → α) (v : Snapshot α Z) (U : Finset α) :=
  precedingSet v ∪ ((domain v).filter fun i => g i ∈ U)

def address (g : α → α) (v : Snapshot α Z) (proj : Finset α → Finset β) :=
  proj ∘ selection g v

def table (g : α → α) (v : Snapshot α Z) (proj : Finset α → Finset β) :=
  FiniteMenu.localTable (address g v proj) (some (address g v proj ∅))

omit [DecidableEq β] in
theorem eval (f : Table β) (U : Finset α) :
    table g v proj f U = f (proj (selection g v U)) - f (proj (precedingSet v)) := by
  simp [table, FiniteMenu.local_some, address, selection]

omit [DecidableEq β] in
theorem normalized (f : Table β) : table g v proj f ∅ = 0 := by
  rw [table, FiniteMenu.local_some, sub_self]

omit [DecidableEq β] in
theorem submodular {f : Table β} (h : IsSubmodular (f ∘ proj)) :
    IsSubmodular (table g v proj f) := by
  intro U V
  have hi : selection g v (U ∩ V) = selection g v U ∩ selection g v V := by
    ext a
    simp only [selection, mem_union, mem_filter, mem_inter]
    tauto
  have hu : selection g v (U ∪ V) = selection g v U ∪ selection g v V := by
    ext a
    simp only [selection, mem_union, mem_filter]
    tauto
  simp only [eval, hi, hu]
  have hh := h (selection g v U) (selection g v V)
  simp only [Function.comp_apply] at hh
  linarith only [hh]

def requests (e : α ↪ γ) (g : α → α) (v : Snapshot α Z) (proj : Finset α → Finset β) :=
  (imageReads (address g v proj) (Mesh.reads (proxy e v) e)).toFinset

def cost (α : Type) [Fintype α] := 4 * Mesh.depth α + 1

omit [Fintype β] in
theorem calls : (requests e g v proj).card ≤ cost α := by
  refine (List.toFinset_card_le _).trans_eq ?_
  simp only [imageReads, List.length_cons, List.length_map, Mesh.reads_length, cost]

def price (e : α ↪ γ) (g : α → α) (v : Snapshot α Z) (proj : Finset α → Finset β)
    (f : Table β) := Mesh.charge (proxy e v) e (table g v proj f)

def sample (e : α ↪ γ) (g : α → α) (v : Snapshot α Z) (proj : Finset α → Finset β)
    (t : α ↪ δ) : Goal β (Bucket.Mark α) :=
  fun f => Mesh.corrected (proxy e v) e t (table g v proj f)

variable {e g v proj} {h : History β}
    (hp : requests e g v proj ⊆ h.toFinset)
    (hs : ∀ f, IsSubmodular f → IsSubmodular (f ∘ proj))
include hp

omit [Fintype β] in
theorem mapped : Mapped (address g v proj) (some (address g v proj ∅)) h
    (Mesh.reads (proxy e v) e) :=
  image_mapped (fun _ hq => List.mem_toFinset.mp (hp (List.mem_toFinset.mpr hq)))

theorem measured : Measured h (price e g v proj) :=
  (mapped hp).measured (Mesh.charge_measured _ _ (List.Subset.refl _))

include hs in
theorem compiled (t : α ↪ δ) :
    Compiles h (8 * Mesh.depth α + 4) (discrete β (Bucket.Mark α)) (sample e g v proj t) :=
  (Mesh.corrected_paid _ e t (List.Subset.refl _)).project_discrete
    (mapped hp) (fun f hf => submodular _ _ _ (hs f hf))

end
end SFM.Repair.Tie
