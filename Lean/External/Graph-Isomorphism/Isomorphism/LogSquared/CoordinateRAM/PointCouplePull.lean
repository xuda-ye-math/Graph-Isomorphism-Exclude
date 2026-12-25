module

public import Isomorphism.LogSquared.CoordinateRAM.PointCutReader
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Join.Recover

@[expose] public section

/-! # Read a successful ambient intersection back in the name stabilizer -/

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

open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches GI.Vector.Coordinates
open GI.RAM.ShortRead
attribute [local instance] pointType ambientEq
variable (a : PointBoard) [Fintype a.I] {r : ℕ}
    (l : LinearLayout a.A a.w a.u r a.p) (q : GeneratorCoset a.fixedGroup)

abbrev embedFixed := namedMap a.D a.upper.subtype
abbrev undoFixed := undo a.D a.upper.subtype a.upper.subtype_injective l a.sources a.sources_top

def meetBack (w : GeneratorCoset a.D.lifted.ambient) :=
  Coupling.pull (a.undoFixed l)
    ((onAmbient a.D l a.s) (Coupling.issue a.embedFixed q w)).answer

variable [∀ i, Fintype (x i).I] {m : α → ℕ}
    (L : ∀ i, LinearLayout (x i).A (x i).w (x i).u (m i) (x i).p)
    (h : Lengths Γ x) (cap : JobTape.HasRoom Γ x)

include h cap in
theorem Lengths.intersectBack (u : ∀ i, GeneratorCoset (x i).fixedGroup)
    (w : ∀ i, GeneratorCoset (x i).D.lifted.ambient)
    (hu : Word Γ (fun i => Pullback.coset (x i).stabilizerAction (u i)))
    (hw : Word Γ (fun i => Pullback.coset (x i).fullAction (w i))) :
    Word Γ (fun i => Solvable.reply (x i).stabilizerAction
      ((x i).meetBack (L i) (u i) (w i))) := by
  have ht := hu.congr fun i => Cut.Join.issueWord (x i).fullAction (x i).embedFixed (u i)
  have g := h.ambientMeet cap L (fun i => Coupling.issue (x i).embedFixed (u i) (w i)) ht hw
  exact g.congr fun i =>
    Cut.Join.recoverWord (x i).fullAction (x i).embedFixed ((x i).undoFixed (L i)) (u i)
      (undo_left (x i).D (x i).upper.subtype (x i).upper.subtype_injective (L i)
        (x i).sources (x i).sources_top) (onAmbient (x i).D (L i) (x i).s) (w i)

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
