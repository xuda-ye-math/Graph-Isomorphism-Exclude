module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Restore.Branches
public import Isomorphism.First.Quartic.Projection.Cyclic.Pairs

@[expose] public section

/-!
# Preserving the ordered compression of a stabilizer reply
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Restore

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Affine.Frame.Coordinate GI.FiniteAlgebra.Transport Module

namespace Visible

variable {α : Type} {Γ : Context α} {z : α → Task}
    {r : ∀ i, (z i).Reading}
variable (h : Visible Γ z r)
include h

theorem shortened {d s : α → ℕ} (R : ∀ i, Numbered (d i) (s i) (z i).H)
    (hw : Word Γ (fun i => Solvable.reply (z i).act (z i).reply)) :
    Word Γ (fun i => Solvable.reply (z i).act (Tables.shrink (R i) (z i).answer)) :=
  GI.RAM.QuarticProjection.Cyclic.shorten (fun i => (z i).act)
    (fun i => (z i).view.faithful.comp (z i).H.subtype_injective)
    (fun i => Tables.Fibers.member (R i)) (fun i => Tables.Fibers.member_spec (R i))
    (fun i => (z i).answer) h.degree (h.restore hw)

end Visible
end GI.RAM.First.Quartic.Inflation.Affine.Restore
