module

public import SFM.EpochCountsTieStep

/-!
# Reading the priority score at all key boundaries

This applies both to one tied group and to the complete sorted order.
It asks for at most one price per nonempty key group beyond the known
starting prefix.
-/

@[expose] public section
namespace SFM.BaseField.Scene
open Finset Interleave Runs Slots
open scoped Classical
noncomputable section

variable {α ι B Z : Type} [DecidableEq α] [Fintype B] [DecidableEq B] [Fintype Z]
    (R : Scene α ι B Z) (P : Finset α) (l : List ι)

variable {d N : ℕ} (hv : Small d N (R.Y ∘ R.label) l)

include hv in
private theorem scan_invoice (ks : List Key) (T : Finset α)
    (hs : ks.Pairwise (· > ·)) (ht : T ∈ R.cuts P l)
    (hp : P ⊆ T) (hh : ∀ j ∈ ks, T ⊆ R.threshold P l j)
    (hr : ∀ i ∈ l, R.key i ∈ ks ∨ R.atom i ⊆ T) :
    ∃ I : Invoice α ks.length d N,
      (∀ f, I.value f = scan R.atom (price R.atom f (R.Y ∘ R.label)) T (order R.key ks l)) ∧
      ∀ i, I.a i ∈ R.cuts P l ∧ I.b i ∈ R.cuts P l := by
  induction ks generalizing T with
  | nil =>
    exact ⟨Invoice.zero _ _ _ _,fun f => Invoice.zero_value f,fun i => Fin.elim0 i⟩
  | cons k ks ih =>
    let U := T ∪ cover R.atom (group R.key k l)
    obtain ⟨hu,hq,hj,hk⟩ := R.cut_step P l hs ht hp hh hr
    obtain ⟨J,hJ,hpaid⟩ := ih U (List.pairwise_cons.mp hs).2 hu hq hj hk
    obtain ⟨z,hz,he⟩ := R.key_number l hv k
    let I : Invoice α 1 d N := ⟨fun _ => U,fun _ => T,fun _ => z,fun _ => hz⟩
    rw [List.length_cons,add_comm]
    refine ⟨I.join J,?_,?_⟩
    · intro f
      rw [Invoice.join_value,hJ,order_cons,scan_append,uniform f T R.atom he]
      simp [Invoice.value,I,U]
    · intro i
      cases i using Fin.addCases with
      | left j => simpa [Invoice.join,I] using (And.intro hu ht)
      | right j => simpa [Invoice.join] using hpaid j

include hv in
theorem sorted_invoice :
    ∃ I : Invoice α R.keys.length d N,
      (∀ f, I.value f = scan R.atom (price R.atom f (R.Y ∘ R.label)) P (R.sorted l)) ∧
      ∀ i, I.a i ∈ R.cuts P l ∧ I.b i ∈ R.cuts P l :=
  R.scan_invoice P l hv _ P keys_ordered (R.start_cut _ _) (Subset.refl _)
    (fun _ _ _ hx => mem_union_left _ hx) (fun i _ => Or.inl (keys_mem (R.label i)))

end
end SFM.BaseField.Scene
