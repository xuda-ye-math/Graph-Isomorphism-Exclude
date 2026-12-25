module

public import GITheory.LogSquared.Positions.PrimitiveTest
public import GITheory.Algebra.Finite.Fields

@[expose] public section

/-!
# Restricting scalars before decomposing the representation
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module


namespace Test

def PrimeTest (n : ℕ) : Prop := ∀ (p : ℕ) [Fact p.Prime], PrimitiveTest (ZMod p) n

variable {E V : Type} [Field E] [Finite E] [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] {n : ℕ}

theorem tuple_of_prime (base : PrimeTest n) (hn : 2 ≤ n) : TupleTest n E V := by
  obtain ⟨p,hp⟩ := CharP.exists E
  let _ : Fact p.Prime := ⟨CharP.char_is_prime E p⟩
  let _ := ZMod.algebra E p
  let _ := Module.compHom V (algebraMap (ZMod p) E)
  have : Finite V := Module.finite_of_finite E
  let _ : Module.Finite (ZMod p) V := Module.Finite.of_finite
  intro H T _ _ _ _ _ ρ q hq hk
  let τ : LinearRight (ZMod p) H V :=
    ⟨fun g => {
        toAddHom := (ρ.act g).toAddMonoidHom.toAddHom
        map_smul' := fun c v => (ρ.act g).map_smul (algebraMap (ZMod p) E c) v },
      ρ.act_one,ρ.act_mul⟩
  exact tuple_of_primitive (base p) hn τ q hq hk

end Test

theorem Named.fourteen_of_prime {G I : Type} [Group G] (A : Named G I)
    [∀ i, Finite (A.E i)] (base : Test.PrimeTest 14) : A.Fourteen :=
  fun _ => Test.tuple_of_prime base (by decide)

end GI.LogSquared.Positions
end

