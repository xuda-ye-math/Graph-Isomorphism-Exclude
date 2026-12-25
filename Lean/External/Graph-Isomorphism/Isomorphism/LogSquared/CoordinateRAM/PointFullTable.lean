module

public import Isomorphism.LogSquared.CoordinateRAM.PointReports
public import Isomorphism.LogSquared.CoordinateRAM.PointFullAction

@[expose] public section

/-! # Compile lifted permutations by testing the images of addressed cells -/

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

def Acts (Γ : Formula.Context α) (x : α → PointBoard)
    (g : ∀ i, (x i).D.lifted.ambient) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ c d : ∀ i, (x (e i)).Cell, Located Δ (fun i => x (e i)) c →
      Located Δ (fun i => x (e i)) d →
      Num Δ (fun i => bit ((x (e i)).raisedTurn (g (e i)) (c i) =
        (x (e i)).fullPoint (d i)))

theorem Lengths.table (h : Lengths Γ x) {g : ∀ i, (x i).D.lifted.ambient}
    (t : Acts Γ x g) :
    Scan.Table Γ (fun i => (x i).fullAction (g i)) := by
  let n := fun i => (x i).points.length
  let m := fun i : Σ i, Fin (n i) => n i.1
  let Δ := (Γ.bindFin n).bindFin m
  let e := fun z : Σ i, Fin (m i) => z.1.1
  have inc : Inclusion Γ Δ e := ⟨fun k => some (some k),fun _ _ => rfl⟩
  have size := h.pull inc
  have test := t inc _ _ (size.locate (fun z => z.1.2) ((Num.finIndex Γ n).liftFin m))
    (size.locate Sigma.snd (Num.finIndex (Γ.bindFin n) m))
  let f := fun i => (x i).fullAction (g i)
  have back : Scan.Table Γ (fun i => (f i)⁻¹) := by
    apply Scan.table h.total
    apply Solvable.uniqueValue (h.total.liftFin n) (fun z => ((f z.1)⁻¹ z.2).isLt)
    exact test.congr fun z => congrArg bit (propext
      ((x (e z)).full_test (g (e z)) z.1.2 z.2))
  exact Word.congr (back.inv h.total) fun i =>
    congrArg (Codec.permutation _).put (inv_inv (f i))

theorem concreteReport (h : Lengths Γ x)
    (s : PermList Γ (fun i => ((x i).D.raised (x i).s).map (x i).fullAction))
    {z : ∀ i, (x i).Reply}
    (r : Word Γ (fun i => Solvable.reply (x i).faithfulAction (z i))) :
    Report Γ x z := by
  refine ⟨_,_,fun i => (x i).upper_injective,h.total,?_,r⟩
  apply Word.congr s
  intro i
  apply congrArg (Codec.permutation _).list.put
  change ((x i).D.raised (x i).s).map (x i).fullAction =
    (x i).sources.map (x i).faithfulAction
  rw [sources,asMembers,List.map_map]
  exact (List.attach_map_val (l := (x i).D.raised (x i).s) (f := ⇑(x i).fullAction)).symm

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
