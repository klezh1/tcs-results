module

public import SFM.MeasuredSampleTimed

/-!
# Explicit signal allowances for the absolute pilot

For N ground labels an assignment to 2^d possible buckets at each
label costs at most N*d signals. Independent public choices are
counted in full, even though they carry no information about the table.
-/

@[expose] public section
namespace SFM.MeasuredSample

def calibBits (N L R k : ℕ) :=
  (2*k+1) * (L * (1024*L * (0 + (7+L+L) + N*(7+L+L))) + R*(0+N))

def drawBits (N L J : ℕ) :=
  let d := 7+L+J
  (max (0+d) (2*L+2+L+1)+1 + N*d) + (0 + (J*(0 + N*d)+1)) + J

def pilotBits (N L R k J : ℕ) := calibBits N L R k + drawBits N L J

end SFM.MeasuredSample

