module

public import Isomorphism.LogSquared.FrameRAM.CoreReturn
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Restore.Translate

@[expose] public section

/-! # Adjoin the normal generators and shift the returned representative in one pass -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

open GI.FiniteAlgebra.Dispatch
variable (v : Node) (c : GeneratorCoset v.H)
    (w : List (v.ambient c)) (Q : Subgroup (v.ambient c))
    (r : Option (GeneratorCoset Q))

abbrev embed := (v.ambient c).subtype.comp Q.subtype

theorem return_eq : v.returnAnswer c w Q r =
    bringBack (w.map (v.ambient c).subtype) (v.embed c Q) c.rep r := by
  cases r with
  | none => rfl
  | some z =>
    simp only [returnAnswer,Result.shift,Batch.adjoin,bringBack,Option.map_some,
      List.map_append,List.map_map]
    rfl

theorem returnWord (z : ∀ i, GeneratorCoset (a i).H)
    (l : ∀ i, List ((a i).ambient (z i))) (K : ∀ i, Subgroup ((a i).ambient (z i)))
    (x : ∀ i, Option (GeneratorCoset (K i))) (hn : Num Γ (fun i => (a i).degree))
    (hw : PermList Γ (fun i => (l i).map ((a i).repr ((a i).ambient (z i)))))
    (hr : Scan.Table Γ (fun i => (a i).act (z i).rep))
    (hx : Word Γ (fun i => Solvable.reply (((a i).act).comp ((a i).embed (z i) (K i))) (x i))) :
    Word Γ (fun i => (a i).output ((a i).returnAnswer (z i) (l i) (K i) (x i))) := by
  have hs : PermList Γ (fun i => ((l i).map ((a i).ambient (z i)).subtype).map (a i).act) := by
    apply Word.congr hw
    intro i
    simp only [List.map_map]
    rfl
  apply Word.congr (Affine.Mixed.RestoreRAM.translate (fun i => (a i).act)
    (fun i => (a i).embed (z i) (K i)) (fun i => (l i).map ((a i).ambient (z i)).subtype)
    (fun i => (z i).rep) x hn hs hr hx)
  intro i
  simp only [return_eq]
  rfl

end Node

end GI.LogSquared.FrameRAM
end
