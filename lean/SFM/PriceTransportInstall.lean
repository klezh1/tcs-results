module

public import SFM.PriceTransportCollect
public import SFM.RestrictionAuditCalibStock
public import SFM.MeasuredSampleBinDraw

/-!
# Simultaneous calibration of all occupied counts in a bin

Every count supplies its corner measurements and the code of a
calibrated record. Only the accuracy statement is probabilistic.
Every physical leaf has all required addresses and a code in the
specified finite alphabet.
-/

@[expose] public section
namespace SFM.MeasuredSample.Mesh.Bin
open Finset PriceTransport RestrictionAudit
open scoped Classical
noncomputable section

variable {α ι β δ : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    [LinearOrder β] [LinearOrder δ] (p : Bin α ι β δ)
    {h : History α} {n L R k J : ℕ} {C : ℝ}

def emptyRecord (ι : Type) : Record (Option ι) := ⟨0,fun _ => 0⟩

def SafeRecord (L R k d : ℕ) (l : History α) (a : Record (Option ι)) :=
  p.Prepared d l a ∧ a ∈ Calib.stock (Option ι) L R k

def Accurate (L d : ℕ) (f : Table α) (a : Record (Option ι)) :=
  p.benchmark d f ≤ p.stored d a f ∧ p.stored d a f ≤ Bucket.limit L (p.benchmark d f)

def Stocked (L R k : ℕ) (l : History α) (a : Records ι) :=
  Ticket.collected (occupied p.key) (fun _ => emptyRecord ι) (p.SafeRecord L R k) l a

variable {p} {a : Records ι}

omit [LinearOrder δ] in
theorem Stocked.installed (ha : p.Stocked L R k h a) : p.Installed h a :=
  fun d hd => (ha.1 d hd).1

omit [LinearOrder δ] in
theorem Stocked.range (ha : p.Stocked L R k h a) (d : ℕ) :
    a d ∈ insert (emptyRecord ι) (Calib.stock (Option ι) L R k) := by
  by_cases hd : d ∈ occupied p.key
  · exact mem_insert_of_mem (ha.1 d hd).2
  · exact mem_insert.mpr (Or.inl (ha.2 d hd))

variable (p)

def initialCalls (ι : Type) [Fintype ι] (L R k : ℕ) :=
  setupCost L R k + (4 * depth ι + 1)

def initialBits (ι : Type) [Fintype ι] (L R k : ℕ) :=
  calibBits (Fintype.card ι + 1) L R k

theorem one_ticket (d : ℕ) (u : Rate ι n L J C) (hR : 16 ≤ R)
    (hk : (L : ℝ)*C ≤ k) :
    ∃ v, Timed h (initialCalls ι L R k) (initialBits ι L R k)
      (Ticket (p.SafeRecord L R k d)) v ∧
      ∀ f, IsSubmodular f → v f (miss (p.Accurate L d f)) ≤ (n : ℝ)^(-C) := by
  obtain ⟨v,hv,he⟩ := Calib.ticket (h := p.correctionReads d ++ h) L R k p d
  refine ⟨v, ?_, ?_⟩
  · unfold initialCalls
    rw [← p.reads_size d]
    apply timed_read
    refine Ticket.map hv id ?_
    intro l hl a ha
    exact ⟨⟨ha.1,fun {_} hx => hl (List.mem_append.mpr (Or.inl hx))⟩,ha.2⟩
  · intro f hf
    have heq : miss (p.Accurate L d f) =
        fun a => Bucket.outside (p.benchmark d f) (Bucket.limit L (p.benchmark d f))
          (p.stored d a f) := by
      funext a
      unfold miss Accurate Bucket.outside Bucket.invalid
      split_ifs <;> norm_num
    rw [heq, he f hf]
    exact p.calibration_accuracy d hf u.positive u.size u.logs u.levels hR u.exponent hk

theorem install (u : Rate ι n L J C) (hR : 16 ≤ R) (hk : (L : ℝ)*C ≤ k) :
    ∃ v, Timed h ((occupied p.key).card * initialCalls ι L R k)
      ((occupied p.key).card * initialBits ι L R k) (Ticket (p.Stocked L R k)) v ∧
      ∀ f, IsSubmodular f → v f (miss (fun a => p.Correct f a L)) ≤
        (occupied p.key).card * (n : ℝ)^(-C) := by
  have ht := Ticket.collect (h := h) (occupied p.key) (fun _ => emptyRecord ι)
    (q := fun _ => initialCalls ι L R k) (b := fun _ => initialBits ι L R k)
    (ε := fun _ => (n : ℝ)^(-C)) (P := p.Accurate L) (E := p.SafeRecord L R k)
    (fun d _ => p.one_ticket d u hR hk)
  simp only [sum_const,smul_eq_mul,nsmul_eq_mul] at ht
  exact ht

end
end SFM.MeasuredSample.Mesh.Bin
