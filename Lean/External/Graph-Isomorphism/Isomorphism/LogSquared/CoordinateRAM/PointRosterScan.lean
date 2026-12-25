module

public import Isomorphism.LogSquared.CoordinateRAM.PointRosterNames

@[expose] public section

/-! # Compute the ordered name stabilizer from generators of an ambient subgroup -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches
open GI.RAM.First.Affine.Chart GI.RAM.QuarticProjection
open GI.RAM.First.Quartic.LabelScheme GI.RAM.ShortRead
attribute [local instance] pointType ambientEq

open GI.Position.Equalizer
namespace RosterRead

theorem scanNames (h : Names Γ x) (S : ∀ i, Subgroup (x i).D.lifted.ambient)
    (s : ∀ i, List (S i)) (top : ∀ i, listGroup (s i) = ⊤)
    (hu : ∀ i, Fintype.card (x i).X ≤ (x i).u)
    {m : α → ℕ} (hm : Num Γ m) (cap : ∀ i, (x i).costNames ≤ m i)
    (w : PermList Γ (fun i => (s i).map ((x i).fullAction.comp (S i).subtype))) :
    PermList Γ (fun i => (nameGenerators (x i).D (S i).subtype (s i)).map
      ((x i).fullAction.comp (S i).subtype)) := by
  let _ : ∀ i, Finite (x i).D.lifted.ambient :=
    fun i => Finite.of_injective _ (x i).D.lifted.mixed_faithful
  let K := fun i => naming (x i).D (S i).subtype
  let f := fun i => (x i).fullAction.comp (S i).subtype
  let t := fun i => nameTest (x i).D (S i).subtype
  have ok := fun i => nameTest_iff (x i).D (S i).subtype
  have b := fun i => name_bound (x i).D (S i).subtype (hu i)
  have d := fun i => (b i).trans (cap i)
  apply Word.congr (Solvable.Selection.small_word K f s t ok h.total hm w d (nameMatches h S))
  intro i
  exact congrArg (Codec.permutation _).list.put (congrArg (List.map (f i))
    (sameScan (K i) (t i) (ok i) (s i) (top i) (d i) (b i)).2)

end RosterRead
end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
