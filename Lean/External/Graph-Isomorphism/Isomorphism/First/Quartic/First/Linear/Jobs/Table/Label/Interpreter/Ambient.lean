module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Interpreter.Ready
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Prefix.Direct
public import GIMachine.First.Joint.Lift.Ambient

@[expose] public section

/-!
# The ambient start is computed from the two generator lists

A scoped conjunction begins at the whole ambient group, before the
subgroup operand is imposed. The product presentation extends the
original generators by the identity first and then appends the
auxiliary ones. Its initial answer is the compressed whole group.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled.Interpreter

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.RAM.First.Quartic GI.RAM.First.Quartic.LabelStack
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Labels
open GI.Faithful GI.Tables GI.Tables.Label

theorem productBase {α : Type} {Γ : Context α} {x : α → Session}
    (Z : ∀ i, LocalBase (x i).d) (base : Base Γ x)
    (degree : Num Γ (fun i => (Z i).degree))
    (gens : PermList Γ (fun i => (Z i).gens.map (Z i).group.subtype)) :
    PermList Γ (fun i => (addAuxiliary (x i).R (Z i)).gens.map
      (addAuxiliary (x i).R (Z i)).action) := by
  apply Word.congr (First.Joint.Lift.ambient_word base.degree degree base.gens gens)
  exact fun i => congrArg (Codec.permutation _).list.put
    (First.Joint.Lift.ambient_eq (x i).R (Z i))

variable {r : Rates} {a : ℕ}

theorem directAccess {α : Type} {Γ : Context α} {z : α → Scene r a}
    (v : Visible Γ z) (h : ∀ i, ¬ IsMulCommutative (z i).factor.U)
    (live : Primitive.Live Γ z (fun i => (z i).direct (h i))) :
    Access Γ (fun i => (z i).problem (h i)) := by
  have parsed := v.parsed h
  have inner : Base Γ (fun i => (z i).inner (h i)) :=
    ⟨live.degree.add parsed.points,productBase (x := fun i => (z i).x)
      (fun i => ((z i).corridor (h i)).Z)
      live.toBase parsed.points parsed.auxiliary⟩
  exact ⟨v.framed h,inner.start⟩

def Solver : Prop :=
  ∀ {α : Type} {Γ : Context α} (p : α → Problem), Access Γ p → Live Γ p → Runs Γ p

theorem direct (loop : Solver) : DirectRuns r a := by
  intro α Γ z v h live
  let p := fun i => (z i).problem (h i)
  have inner := loop p (directAccess v h live) (v.port h live)
  have restore := Plays.finish inner
    (v := fun i => (z i).response ((z i).direct (h i)))
    (fun e ans => (v.reindex e).finish (fun i => h (e i)) ans)
  exact restore.congr (fun i => ((z i).direct_visible (h i)).symm) (fun _ => rfl)

end GI.Quartic.TableRAM.Primitive.Labelled.Interpreter

