module

public import Isomorphism.LogSquared.CoordinateRAM.SpecialSeed
public import GIReduce.LogSquared.Coordinates.ReadySeed

@[expose] public section

/-! # The precise field instances and constant coordinate of the accepted trial -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}


open GI.LogSquared.Coordinates.Native GI.LogSquared.Wide.Wire.ModelPlay
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.FiniteAlgebra Module

namespace Recognized

abbrev fieldList (B : Format) : Fintype B.K := Fintype.ofList B.table.rows B.table.all

abbrev scalars (B : Format) : Algebra (ZMod B.p) B.K := by
  let _ := fieldList B
  have : CharP B.K B.p := charP_of_card_eq_prime_pow
    (show Fintype.card B.K = B.p^B.a by
      rw [← Nat.card_eq_fintype_card]
      exact PowerCode.size B.p B.a)
  exact ZMod.algebra B.K B.p

def extendPrime {F : Type} [Field F] (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) F] (f : F →+ ZMod p) : Dual (ZMod p) F :=
  f.toZModLinearMap p

def constant (B : Format) :
    let _ := scalars B
    Dual (ZMod B.p) B.K := by
  let _ : Algebra (ZMod B.p) B.K := scalars B
  let r : B.K →+ ZMod B.p := Readout.constant B.p B.a
  exact extendPrime (F := B.K) B.p r

theorem constant_base (B : Format) (x : B.K) :
    let _ := scalars B
    constant B x = (show B.V from x) 0 := rfl

end Recognized

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
