module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightReadGens

@[expose] public section

/-! # Construct all initial data on the issued tickets -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module
open GI.LogSquared.Positions.Mixed GI.RAM.First.Quartic.LabelScheme
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace StackRead
open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates GI.LogSquared.Models
open PointBoard PointBoard.BranchPlan
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq productEq
open scoped GI.LogSquared.Positions.Mixed.Stack
open PrefixRead PointBoard.BranchPlan.Reached

variable {x : α → PointBoard} {r : α → ℕ} [∀ i, Fintype (x i).I]
    {d : ∀ i, (x i).BranchPlan (r i)} {u : ∀ i, Stored (d i)}
    {w : ∀ i, ProductWork (u i)} (s : ∀ i, Setup (w i))

theorem LightCall.list_eq (c : LightCall) :
    c.hit.deck.D.gens c.i.1.1 c.i.1.2 = c.gens := by
  dsimp only [Hit.deck,Hit.rows,GI.LogSquared.Positions.Mixed.Chart.data]

theorem dataOnTickets (h : LightBoard Γ x) (cap : Num Γ (fun i => rowCap (x i).u (r i)))
    (f : FixedLetters Γ x) (z : Sizes Γ x)
    (a : Arithmetic s Γ) (b : Seeds s Γ) (wrd : Acts s Γ) : LightInputs s Γ := by
  intro β Δ e inc p hp v hv m wm hm j hj g wg hg
  let t := @issued β (x ∘ e) (r ∘ e) (fun z => inferInstanceAs (Fintype (x (e z)).I))
        (fun z => d (e z)) (fun z => u (e z)) (fun z => w (e z)) (fun z => s (e z)) p v m hm j g hg
  have read : LightCall.Physical Δ t := ⟨h.pull inc,hp,Arithmetic.pull s a inc,
    Seeds.pull s b inc,Acts.pull s wrd inc⟩
  have k := generatorList v m j (h.pull inc) hv (cap.weaken inc) (f.pull inc) (z.pull inc)
    wm hm hj
  refine read.initial ?_ (representative v g wg) hv.pivot
  apply Word.congr k
  intro i
  exact congrArg (Codec.permutation _).list.put
    (congrArg (List.map ((p i).allowedAction (u (e i)))) (t i).list_eq)

end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
