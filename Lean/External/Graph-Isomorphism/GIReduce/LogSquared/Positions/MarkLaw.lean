module

public import GIReduce.LogSquared.Positions.MarkPull

@[expose] public section

/-!
# The three-map law for a marked comparison with fixed position names
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport

namespace Prefix
variable {G I Q K : Type} [Group G] [Group K] [Group Q]
    (A : Named G I) (f : G →* Q)

abbrev Check (K : Type) := G × K → A.Frame → Option I → Prop

def Law (P : Check A K) : Prop :=
  ∀ (g h k : G × K) (m : A.Frame) (i : Option I),
    P g (shifted A (k.1⁻¹*h.1) m) i → P h (shifted A (k.1⁻¹*h.1) m) i → P k m i →
    P (g*h⁻¹*k) m i

end Prefix

open GI.LogSquared.Coordinates GI.Vector.Coordinates GI.FiniteAlgebra Module
open GI.Position.Batches.Mixed
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ} (D : Atlas A w u p)

namespace Chart
variable [DecidableEq X] {S : Type} [Group S] (η : S →* D.lifted.ambient)

variable (fixedNames : ∀ g, ∀ x : Heavy A w u, (η g).val.outer x.val = x.val)

variable {F V C : Type} [Field F] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F D.lifted.ambient V C) {r : ℕ}

variable (x y : V) (E : Choices D R x) (z : D.lifted.ambient)
    (B J : Short A w u r) (q : GeneratorCoset S)

open Coupling GI.FiniteAlgebra.Transport
variable (a : Pivot D η R x y z B J q)

def check : Prefix.Check (atBatch D R x B) (remainder D η B) :=
  fun b m i => passesMark D η R x y E z B J q a b.1 b.2 (m,i)

theorem check_law (hc : D.lifted.LocalCommutes R) :
    Prefix.Law (atBatch D R x B) (check D η R x y E z B J q a) := by
  intro g h k m i hg hh hk
  have e := mark_entry D η R x y E z B J q a hc
  apply (e _ _ _).mpr
  have hm := (e g _ i).mp hg
  have hn := (e h _ i).mp hh
  have ho := (e k _ i).mp hk
  rw [map_mul,map_mul,map_inv,mul_inv_rev,mul_inv_rev,← mul_assoc]
  apply R.entry_ternary ho hn hm
  rw [inv_inv,← map_inv,← map_mul]
  intro c he w hw
  exact mark_pull D η R x E B (k⁻¹*h) m i he w hw

end Chart

end Mixed
end GI.LogSquared.Positions
end

