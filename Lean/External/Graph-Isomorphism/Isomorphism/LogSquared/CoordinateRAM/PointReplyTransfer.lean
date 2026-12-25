module

public import Isomorphism.LogSquared.CoordinateRAM.PointFinishProducts
public import GIMachine.First.Atom.Lift.Result

@[expose] public section

/-! # Transfer a successful coset or a failure between aligned actions -/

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

theorem transferReply {G : α → Type} [∀ i, Group (G i)] {n m : α → ℕ}
    (f : ∀ i, G i →* Perm (n i)) (u : ∀ i, G i →* Perm (m i))
    (inj : ∀ i, Function.Injective (f i)) (s : ∀ i, List (G i))
    (top : ∀ i, listGroup (s i) = ⊤) (hn : Num Γ n) (hm : Num Γ m)
    (hf : PermList Γ (fun i => (s i).map (f i)))
    (hu : PermList Γ (fun i => (s i).map (u i)))
    (z : ∀ i, Option (GeneratorCoset (G i)))
    (hz : Word Γ (fun i => Solvable.reply (f i) (z i))) :
    Word Γ (fun i => Solvable.reply (u i) (z i)) := by
  obtain ⟨l,g⟩ := Solvable.parts f z hn hz
  refine Solvable.assemble u z (Solvable.absent f z hz) ?_ ?_
  · exact Atom.Lift.transfer f u inj s (fun i => Solvable.generators (z i))
      top hn hm hf hu l
  · have r := Atom.Lift.transfer f u inj s (fun i => [Solvable.representative (z i)])
      top hn hm hf hu ((Num.const Γ 1).put.append (Word.append g (Word.const Γ [])))
    exact r.get hm (i := fun _ => ⟨0,Nat.lt_succ_self 0⟩) (Num.const Γ 0)

theorem identities {m n : α → ℕ} (hm : Num Γ m) (hn : Num Γ n) :
    PermList Γ (fun i => List.replicate (n i) (1 : Perm (m i))) := by
  let t := fun i => List.range (n i)
  have len : Num Γ (fun i => (t i).length) := hn.congr fun _ => List.length_range.symm
  have v := Atom.Probe.mapTables (l := t) (fun i _ => (1 : Perm (m i)))
    len (Scan.Table.identity (hm.liftFin (fun i => (t i).length)))
  apply Word.congr v
  intro i
  simp [t,List.map_const']

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
