module

public import SFM.MeasuredSamplePost
public import SFM.FiniteMenuProjectedLaw

/-!
# Measurements on a minor and reuse of local records

A local address is a fixed function of the physical addresses and all
values may share a single offset. The returned code keeps its local
coordinates, and the payment certificate records that their images
and the offset have actually been read. Thus a later draw can be made
in exactly the same local table without repeating the setup.
-/

@[expose] public section
namespace SFM.MeasuredSample

open Finset Kernels FiniteMenu FiniteMenu.Simulation
open scoped Classical
noncomputable section

variable {α β γ : Type} [Fintype α] [Fintype β]
    {φ : Finset β → Finset α} {o : Option (Finset α)}
    {h : History α} {l : History β}

def Mapped (φ : Finset β → Finset α) (o : Option (Finset α))
    (h : History α) (l : History β) : Prop :=
  (∀ a ∈ l, φ a ∈ h) ∧ (offset o).Supported h

omit [Fintype α] [Fintype β] in
theorem Mapped.mono {t : History α} (hp : Mapped φ o h l) (ht : h ⊆ t) : Mapped φ o t l :=
  ⟨fun a ha => ht (hp.1 a ha), support_mono hp.2 (fun _ hu => ht hu)⟩

def within (φ : Finset β → Finset α) (o : Option (Finset α))
    (D : Decoder β γ) : Decoder α γ where
  Code := D.Code
  eval f c := D.eval (localTable φ o f) c
  paid h c := ∃ l, Mapped φ o h l ∧ D.paid l c

def Ready (φ : Finset β → Finset α) (o : Option (Finset α))
    (h : History α) (c : Form (Finset β)) : Prop :=
  (within φ o (scalar β)).paid h c

variable {c : Form (Finset β)}

theorem Ready.mono {t : History α} (hc : Ready φ o h c) (ht : h ⊆ t) : Ready φ o t c := by
  obtain ⟨k,hp,hc⟩ := hc
  exact ⟨k,hp.mono ht,hc⟩

theorem Ready.supported (hc : Ready φ o h c) : (project φ o c).Supported h := by
  obtain ⟨_,hp,hc⟩ := hc
  exact project_supported hc hp.1 hp.2

theorem Ready.measured (hc : Ready φ o h c) :
    Measured h (fun f => c.eval (localTable φ o f)) :=
  ⟨_, Public.const _ (project φ o c), fun f => ⟨hc.supported, eval_project _ _ _ f⟩⟩

variable [DecidableEq α] [DecidableEq β] {q : ℕ} {D : Decoder β γ} {v : Goal β γ}

theorem Compiles.within (hv : Compiles l q D v) (hp : Mapped φ o h l)
    (hf : ∀ f, IsSubmodular f → IsSubmodular (localTable φ o f)) :
    Compiles h q (MeasuredSample.within φ o D) (fun f => v (localTable φ o f)) := by
  obtain ⟨F,b,hF⟩ := hv
  obtain ⟨p,hs,hl⟩ := hF F (Subset.refl _) l (List.Subset.refl _)
  refine ⟨projections (Finset α) (FiniteMenu.forms (menu F)), b, fun G hG t ht => ?_⟩
  let e := Projected.of_subset (menu F) φ o hG
  have hpt := hp.mono ht
  refine ⟨fun r => e.policy hpt.1 hpt.2 (p (e.decode l r)), fun r => ?_, fun f hsub g => ?_⟩
  · exact e.safe hpt.1 hpt.2 _ (hs _) (fun k _ hk ho _ hc => ⟨k, ⟨hk,ho⟩,hc⟩)
  · have hd : e.decode l (observe G f t) = observe F (localTable φ o f) l :=
      e.decode_eq hpt.1 hpt.2 _
    refine (e.policy_payoff f (fun c => g (D.eval (localTable φ o f) c)) hpt.1 hpt.2
      (p (e.decode l (observe G f t)))).trans ?_
    rw [hd]
    exact hl _ (hf _ hsub) _

theorem Compiles.project_discrete {v : Goal β γ} (hv : Compiles l q (discrete β γ) v)
    (hp : Mapped φ o h l) (hf : ∀ f, IsSubmodular f → IsSubmodular (localTable φ o f)) :
    Compiles h q (discrete α γ) (fun f => v (localTable φ o f)) :=
  (hv.within hp hf).post (d := 0) (k := fun z _ g => g z)
    (fun t _ z _ => fixed t 0 z)

end
end SFM.MeasuredSample
