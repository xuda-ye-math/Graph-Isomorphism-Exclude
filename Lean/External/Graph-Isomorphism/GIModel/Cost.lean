module

public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# Uniform cost parameters

The graph bound uses the public degree bound. Internal reductions use the degree they
compute from the input, raised to at least five. No exponent depends on an instance.
-/

namespace GI

def loglogUp (d : ℕ) : ℕ := 1 + Nat.log 2 (1 + Nat.log 2 (d + 4))

def Budget (C a b n d : ℕ) : ℕ :=
  C * 2 ^ (a * d * loglogUp d) * (n + 2) ^ b

/-- The internal degree determines all three scales in G3. -/
structure Scales where
  d : ℕ

namespace Scales

def r (s : Scales) : ℕ := Nat.clog 2 (s.d + 2)

def P (s : Scales) : ℕ := 2 ^ (s.r ^ 2)

def W (s : Scales) : ℕ := 2 ^ s.d

/-- Integer upper scale for the mixed local work in G3. -/
def F (s : Scales) : ℕ := 2 ^ (s.d * loglogUp s.d)

end Scales

/-- Maximal input quantities from G1 and G3. Use zero for absent dimensions
or characteristics. The characteristic is charged by value. -/
structure Size where
  bits : ℕ
  degree : ℕ
  dimension : ℕ
  characteristic : ℕ

def Size.bound (s : Size) : ℕ :=
  max 16 (max s.bits (max s.degree (max s.dimension s.characteristic)))

end GI
