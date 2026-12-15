module

public import SFM.FilterSlice

/-!
# Public replay of all graph registers and past decisions

At a supported work boundary the graph actually stored by the program
equals the canonical sweep graph. In the same induction, every earlier
charged first endpoint has disappeared and every pending setup has no
previous quiet test.
-/

@[expose] public section
namespace SFM.Prior.Control.Program
open Finset Budget RestrictionAudit InformationCost Information Movement Resample
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} {H : Ground n → Type}
    {I J B : Type} [Fintype ι] [Fintype I] [Fintype B]
    {M : Kernels.Menu (SetAt n) I J}
    {F : Program T ι B H M} {π : Input n ι} {e : Tag T}
    {s : Scale} {A : Review T ι H} {D : FilterAccess ι H}
    {forecast : Node T ι H → ι → Prop}
    {x : World ι I B T} {i j t : ℕ} {r u : Node T ι H}
    {g : Ground n} {b : ℕ} {E : Epoch g ι} {d : H g}

theorem check_ready (hx : 0 < (F.paths π).μ.p x) (h : F.checks π e t x) :
    ∃ r, F.At π x t r ∧ tagAt r = e ∧ (F r).first := by
  obtain ⟨v,hv,_,he,hf⟩ := (source T ι H).checked_at (P M) (F.run π) π (blank T ι H)
    T enabled (fun u => (F u).first) e h
  exact ⟨v,⟨hx,h.1.le,hv⟩,he,hf⟩

namespace Slice
variable (S : F.Slice π e) (V : F.Valid A s π) (C : F.Filtered A s π D forecast)

structure Scanned (S : F.Slice π e) (D : FilterAccess ι H)
    (x : World ι I B T) (t : ℕ) {g : Ground n} (E : Epoch g ι) (d : H g) : Prop where
  prior : D.prior d = S.node.rows S.ready.positive
  store : D.store d = S.timeline.frame t x
  pending : D.pending d → ∀ k < t, ¬F.checks π e k x
  fresh : ∀ k < t, ∀ q, F.issued π e k x = some q → q.1 ∉ g.liveOrigins E.live

include V in
theorem replay (hx : 0 < S.law.p x) (v : F.At π x t r) (ht : t < T)
    (hr : tagAt r = e) (hs : r.data.stage = .work g b E d) (h : S.Scanned D x t E d) :
    S.timeline.frame (t+1) x = D.next π r v.positive (F r) E d := by
  have hb : S.time ≤ t := ((S.same_work V hx v hr hs).1.symm.le.trans
    (V.ordered.path v hs).1.le)
  by_cases hw : (F r).sweeping
  · have ha := (S.awake v).mpr ⟨hb, hr, hw⟩
    have he := (source T ι H).replay_sweep V.ordered.stores (bits (target π)) n
      S.ready e (fun a => (F a).sweeping) ht hx ha v
    have hh : (fun i => ¬ ((source T ι H).now r).lost e i) = E.keep := by
      rw [← hr]
      exact funext fun i => propext (V.ordered.kept v hs i)
    rw [FilterAccess.next,ite_eq_left hw,h.prior,h.store]
    rw [hh] at he
    exact he
  · have hn : ¬ S.timeline.awake t x := fun h => hw ((S.awake v).mp h).2.2
    rw [FilterSweep.Timeline.frame_next,ite_eq_right hn,FilterAccess.next,ite_eq_right hw,h.store]

include V C in
theorem active_after (hx : 0 < S.law.p x) (v : F.At π x t r) (ht : t < T)
    (hr : tagAt r = e) (hc : (F r).sweeping ∨ (F r).merging ≠ none ∨ (F r).first) :
    S.time < t := by
  obtain ⟨g,b,E,d,hs⟩ := (V.filter_at C v ht).launch.work hc
  rw [← (S.same_work V hx v hr hs).1]
  exact (V.ordered.path v hs).1

include V C in
theorem scan (hx : 0 < S.law.p x) (v : F.At π x t r)
    (hr : tagAt r = e) (hs : r.data.stage = .work g b E d) :
    S.Scanned D x t E d := by
  induction t using Nat.strong_induction_on generalizing r E d with
  | ind t ih =>
  have ht : t < T := V.ordered.before v (by simp [enabled,hs])
  have hb := (S.same_work V hx v hr hs).1
  obtain ⟨i,u,h⟩ := V.previous_visit v ((Nat.zero_le _).trans_lt (V.ordered.path v hs).1)
  have hi := h.later.trans ht
  have hg : SFM.Prior.Control.tag T b = e := by rw [hb]; exact S.tag V
  rcases h.source V hs with ⟨ht',hu,hu'⟩ | ⟨hbi,E',d',hu⟩
  · have he : i = S.time := ht'.trans hb
    have hus : u = S.node := Macro.start_inj (h.first.state.symm.trans
      (show F.atTime π i x = Macro.start S.node from by rw [he]; exact (S.at_birth hx).state))
    have hsb : r.data.stage = .work g u.data.past.time E d := by rwa [hu,ht']
    obtain ⟨h₁,h₂,_⟩ := (h.after V C).enter _ _ _ hu' hsb
    have hn : ¬S.timeline.awake i x := fun h' =>
      (S.active_after V C hx h.first hi ((S.awake h.first).mp h').2.1
        (.inl ((S.awake h.first).mp h').2.2)).ne he.symm
    have early (k : ℕ) (hk : k < t) (a) (hv : F.At π x k a)
        (ha : tagAt a = e) (hh : (F a).merging ≠ none ∨ (F a).first) : False := by
      have hk' := S.active_after V C hx hv (hk.trans ht) ha (.inr hh)
      exact (h.busy k (he.trans_lt hk') hk).not_ready hv.state
    refine ⟨h₁.trans ?_, ?_, ?_, ?_⟩
    · subst u
      rfl
    · rw [h₂,S.skip h,FilterSweep.Timeline.frame_next,ite_eq_right hn,he,S.start]
    · intro _ k hk hc
      obtain ⟨a,hv,ha,hf⟩ := check_ready (S.positive hx) hc
      exact early k hk a hv ha (.inr hf)
    · intro k hk q hq
      obtain ⟨a,hv,ha,hf⟩ := issue_ready (S.positive hx) (hk.trans ht) hq
      exact (early k hk a hv ha (.inl (by rw [hf]; simp))).elim
  · have he : tagAt u = e := by rw [tagAt,hu]; exact hg
    have hp := ih i h.later h.first he hu
    obtain ⟨h₁,h₂,h₃,h₄⟩ := (h.after V C).stay _ _ _ _ _ _ hu hs
    refine ⟨h₁.trans hp.prior, ?_, ?_, ?_⟩
    · rw [h₂,S.skip h,S.replay V hx h.first hi he hu hp]
    · intro hd k hk hc
      rcases lt_trichotomy k i with hki | hki | hki
      · exact hp.pending (h₄ hd).1 k hki hc
      · subst k
        exact (h₄ hd).2 ((checks_at h.first).mp hc).2.2.2
      · obtain ⟨_,hv,_⟩ := check_ready (S.positive hx) hc
        exact (h.busy k hki hk).not_ready hv.state
    · intro k hk q hq
      rcases lt_trichotomy k i with hki | hki | hki
      · exact fun hm => hp.fresh k hki q hq (h₃.subset hm)
      · subst k
        rw [issued_at h.first,ite_eq_left he] at hq
        rw [hq] at h₃
        exact h₃.charged.2.2.2
      · obtain ⟨_,hv,_⟩ := issue_ready (S.positive hx) (hk.trans ht) hq
        exact ((h.busy k hki hk).not_ready hv.state).elim

end Slice
end
end SFM.Prior.Control.Program
