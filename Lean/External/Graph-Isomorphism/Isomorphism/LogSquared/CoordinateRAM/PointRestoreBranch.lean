module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreMerge

@[expose] public section

/-! # Merge in the faithful action restricted to a successful trial -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.Position.Batches GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace PointBoard.Correction

open GI.LogSquared.Positions.Mixed.Chart

variable {G : Type} [Group G] {m : ℕ}

abbrev act (u : G →* Perm m) (z : GeneratorCoset G) := u.comp (branch z).subtype

theorem branchRaw (u : G →* Perm m) (hu : Function.Injective u) (z : GeneratorCoset G)
    (zs : List (Option (GeneratorCoset (branch z)))) :
    Listed.Merge.raw m (Codec.nat.put zs.length ++ zs.flatMap (Solvable.reply (act u z))) =
      Solvable.reply (act u z) (GeneratorCoset.merge zs) := by
  have h : Function.Injective (act u z) := hu.comp (branch z).subtype_injective
  let R : Numbered m m (branch z) :=
    { action := act u z
      injective := h
      gens := internal z.generators
      generated := internal_generated _
      classBound := GI.GammaHat.of_injective _ h (GI.GammaHat.perm (by simp)) }
  have eq := Listed.Merge.raw_eq R zs
  rw [Listed.Merge.stream_eq] at eq
  exact eq

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
