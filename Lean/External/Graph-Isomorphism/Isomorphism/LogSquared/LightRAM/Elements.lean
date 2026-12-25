module

public import Isomorphism.LogSquared.LightRAM.Pointwise
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Prime.Elements

@[expose] public section

/-! # Generators of a row subgroup in the retained action -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula Image GI.Position.Equalizer GI.RAM.Quartic
open GI.Faithful GI.Position.Batches.Mixed GI.Primitive Module
open GI.FiniteAlgebra (Coordinates)

open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover
open EqualizerRAM

namespace Job

variable (x : Job) (j : x.Index)

abbrev localGroup := x.N.A.batch (x.row j)

abbrev localAct : x.localGroup j →* Perm x.x.width :=
  x.amb.comp (x.localGroup j).subtype

theorem local_faithful : Function.Injective (x.localAct j) :=
  (ambient_faithful x.N.R x.B.v).comp (x.localGroup j).subtype_injective

abbrev groupGenerators := x.N.A.batchGenerators x.N.R.domain x.N.R.positions x.N.R.ambient
  x.N.R.complete x.N.R.ambient_top (x.row j)

abbrev elements := x.N.R.elements (x.row j)

theorem internalized : (x.groupGenerators j).map (x.localAct j) =
    (x.supported (x.row j)).map x.amb :=
  Prime.internal_map x.amb _ _ (x.N.A.supported_group x.N.R.domain x.N.R.positions x.N.R.ambient
    x.N.R.complete x.N.R.ambient_top _)

end Job

variable {α β : Type} {Γ : Context α} {Δ : Context β} {x : α → Job}

namespace Visible

open GI.RAM.Auxiliary.SingleExponential
variable {aux : Solver} (h : Visible aux Γ x)
include h

variable (j : ∀ i, (x i).Index) (u : Shown Γ (fun i => board (x i).x)
    (fun i => (x i).row (j i)))
include u

theorem groupGenerators :
    PermList Γ (fun i => ((x i).groupGenerators (j i)).map ((x i).localAct (j i))) :=
  Word.congr (h.supported _ u)
    (fun i => congrArg (Codec.permutation _).list.put ((x i).internalized (j i)).symm)

end Visible

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
