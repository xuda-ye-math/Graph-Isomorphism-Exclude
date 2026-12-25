module

public import GIReduce.LogSquared.Positions.BlockHomogeneous
public import GIReduce.LogSquared.Positions.StackSolve

@[expose] public section

/-!
# A linear right action as a cyclic request over the scalar algebra
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Sections
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport MulOpposite
variable {k G W : Type} [Field k] [Group G] [AddCommGroup W] [Module k W]

abbrev scalarModule (k W : Type) [Field k] [AddCommGroup W] [Module k W] : Module kᵐᵒᵖ W :=
  Module.compHom W (RingEquiv.toOpposite k).symm.toRingHom

variable (ρ : LinearRight k G W)

def projective : ProjectiveRight k G W where
  act g := LinearEquiv.ofBijective (ρ.act g) (ρ.bijective g)
  act_mul g h := ⟨1,fun v => (ρ.act_mul g h v).trans (one_smul k _).symm⟩

def scalarTask (x y : W) : Set G :=
  letI := scalarModule k W
  mixedSet (projective ρ) k x y

theorem scalar_eq (x y : W) :
    scalarTask ρ x y = {g | ∃ a : kˣ, (a : k) • ρ.act g x = y} := rfl

def scalarContext :
    letI := scalarModule k W
    letI : IsScalarTower k kᵐᵒᵖ W := ⟨fun c a v => mul_smul c a.unop v⟩
    Context k G W k :=
  letI := scalarModule k W
  letI : IsScalarTower k kᵐᵒᵖ W := ⟨fun c a v => mul_smul c a.unop v⟩
  ⟨projective ρ,ρ.act_one,fun g v a => map_smul (ρ.act g) a v⟩

end Sections

end Blocks

end Mixed
end GI.LogSquared.Positions
end

