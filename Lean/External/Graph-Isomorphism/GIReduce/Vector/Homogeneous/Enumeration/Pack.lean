module

public import GIReduce.Vector.Homogeneous.Enumeration.PrimitivePrice
public import GIReduce.Vector.Homogeneous.Enumeration.Outer
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Pack
public import GITheory.FPT.Estimates

@[expose] public section

/-!
# Visible matching at a uniform logarithmic request price

The classification input supplies a fixed exponent for exceptional
automorphisms. Large alternating sections use their natural letters.
The resulting provider charges each table occurrence independently
of the class parameter of its permutation cover.
-/

noncomputable section

namespace GI.Vector.Homogeneous.Terminal.Row.Enumeration

open GI.Tables

def familyExponent : ℕ := max 17408 ((2 * GI.CFSG.rootExponent) ^ 2)

def publicRates (op : ℕ) : Rates :=
  let r := internalRates (seed op) familyExponent
  let e := primitivePower (seed op) familyExponent
  rates r.operation (outer r e e)

def provider (main : GI.CFSG.Factors) (op : ℕ) {d : ℕ} (hd : 5 ≤ d) :
    Terminal.Enumeration.MatchProvider (publicRates op) d :=
  general (service (seed op) hd main.aut)

theorem operation (op : ℕ) : (publicRates op).operation = op := rfl

end GI.Vector.Homogeneous.Terminal.Row.Enumeration
