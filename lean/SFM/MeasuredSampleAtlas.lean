module

public import SFM.MeasuredSampleBinCache
public import SFM.RepairBinCarrier

/-!
# Selecting realized charts from the catalogue

A name consists of a translated bin number and its complete stored
snapshot. The finite index set keeps just names realized at some
interior phase. For a changed table, the clean current bins have names
in the old index set. The omitted set is charged to movement and to
the two boundary bins.
-/

@[expose] public section
namespace SFM.MeasuredSample.Atlas

open Finset Repair Repair.Phases Repair.Phases.Scores
open scoped Classical
noncomputable section

variable {A Ω Ψ Z : Type} [Fintype A] [Fintype Ω] [Fintype Ψ] [Fintype Z]
    (c : Front A Ω Z) (d : Front A Ψ Z) {θ : ℝ} {b : ℕ} {U : Finset A}

def live (θ : ℝ) := univ.image (c.active.raw .bin θ)

def snapshot (θ : ℝ) (b : ℕ) := Bins.name c.birth θ (b + c.birth.shift .bin θ)

def saved := (Bins.catalogue c.birth).filter fun x =>
  ∃ θ b, c.Interior θ b ∧ snapshot c θ b = x

abbrev Index := ↥(saved c)

omit [Fintype Ω] in
theorem size {T : ℕ} (he : c.birth.allEvents.card ≤ c.birth.sites.card +
    Fintype.card (Signs Z) * (2*c.birth.sites.card + T)) :
    Fintype.card (Index c) ≤
      2 * (2 * c.birth.sites.card + Fintype.card (Signs Z) * (2*c.birth.sites.card + T)) := by
  rw [Fintype.card_coe]
  exact (card_le_card (filter_subset _ _)).trans (Bins.initial _ he)

omit [Fintype Ω] in
theorem realized (x : Index c) : ∃ θ b, c.Interior θ b ∧ snapshot c θ b = x.val :=
  (mem_filter.mp x.property).2

def phase (x : Index c) := (realized c x).choose
def raw (x : Index c) := (realized c x).choose_spec.choose

omit [Fintype Ω] in
theorem interior (x : Index c) : c.Interior (phase c x) (raw c x) :=
  (realized c x).choose_spec.choose_spec.1

omit [Fintype Ω] in
theorem name_eq (x : Index c) : snapshot c (phase c x) (raw c x) = x.val :=
  (realized c x).choose_spec.choose_spec.2

def dirty (U : Finset A) (θ : ℝ) :=
  (live d θ).filter (fun b => b + d.birth.shift .bin θ ∈
    Bins.dirty c.birth d.birth U d.T θ)

omit [Fintype Ω] in
theorem dirty_size {C D : ℕ} (hs : Stable c.birth d.birth U)
    (hp : ∀ i, 1 ≤ c.birth.plain i) (hl : 0 ≤ θ) (hu : θ ≤ 1)
    (hc : ∀ a b, |c.birth.plain a - c.birth.plain b| * c.birth.K ≤
        (C : ℝ) * displacement a b)
    (hd : ∀ i ∈ U, displacement (c.birth.pos i) (d.birth.pos i) ≤ D) :
    (dirty c d U θ).card ≤ U.card * (C*D+1) + 2 := by
  refine le_trans ?_ (Bins.changed hs c.balanced.positive hp hl hu hc hd d.T)
  exact card_le_card_of_injOn (fun b => b + d.birth.shift .bin θ)
    (fun _ hb => (mem_filter.mp hb).2)
    (fun _ _ _ _ he => Nat.add_right_cancel he)

theorem translated (hl : 0 ≤ θ) (hu : θ ≤ 1) (hb : b ∈ live d θ) :
    b + d.birth.shift .bin θ ∈ Bins.namesAt d.birth θ := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hb
  exact mem_image.mpr ⟨d.u i,mem_univ _,by rw [location_eq d.balanced hl hu,
    d.collapse.raw_eq (d.selected i)]⟩

omit [Fintype A] [Fintype Z] in
theorem between (hb : b ∈ live d θ) :
    d.birth.rawAt .bin θ 0 ≤ b ∧ b ≤ d.birth.rawAt .bin θ d.T := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hb
  rw [d.collapse.site_eq, d.collapse.site_eq, rawAt_eq d.active]
  exact ⟨rawAt_mono d.mono _ _ (d.collapse.live i).1.le,
    rawAt_mono d.mono _ _ (d.collapse.live i).2.le⟩

omit [Fintype Ω] in
theorem retained (hs : Stable c.birth d.birth U) (ht : c.T = d.T)
    (hg : ∀ i ∉ U, c.g i = d.g i) (hl : 0 ≤ θ) (hu : θ ≤ 1)
    (hb : b ∈ live d θ) (hd : b ∉ dirty c d U θ) :
    d.Interior θ b ∧ ∃ x : Index c, snapshot c (phase c x) (raw c x) = snapshot d θ b ∧
      ∀ i, inside ((snapshot c (phase c x) (raw c x)).2 i) → c.g i = d.g i := by
  have hd' : b + d.birth.shift .bin θ ∉ Bins.dirty c.birth d.birth U d.T θ :=
    fun h => hd (mem_filter.mpr ⟨hb,h⟩)
  obtain ⟨hn,he,ha,h₀,h₁⟩ := Bins.retained_name hs hg (translated d hl hu hb) hd'
  have hd₀ : b ≠ d.birth.rawAt .bin θ 0 := fun h => h₀ (congrArg (· + d.birth.shift .bin θ) h)
  have hd₁ : b ≠ d.birth.rawAt .bin θ d.T := fun h => h₁ (congrArg (· + d.birth.shift .bin θ) h)
  have hx := between d hb
  have hi : d.Interior θ b := ⟨hl,hu,lt_of_le_of_ne hx.1 hd₀.symm,lt_of_le_of_ne hx.2 hd₁⟩
  have hi' : c.Interior θ b := by
    simpa only [Front.Interior,rawAt,hs.plain,hs.K,ht] using hi
  have hx' : snapshot c θ b = snapshot d θ b := by
    unfold snapshot
    rw [show c.birth.shift .bin θ = d.birth.shift .bin θ by simp [shift,hs.K]]
    exact he
  let x : Index c := ⟨snapshot d θ b,mem_filter.mpr ⟨hn,θ,b,hi',hx'⟩⟩
  refine ⟨hi,x,name_eq _ _,?_⟩
  rw [name_eq,show x.val = snapshot d θ b from rfl]
  unfold snapshot
  rw [← he]
  exact ha

end
end SFM.MeasuredSample.Atlas

