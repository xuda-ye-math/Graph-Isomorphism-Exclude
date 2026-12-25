module

public import Isomorphism.LogSquared.WideRAM.Write
public import Isomorphism.LogSquared.WideRAM.Pull
public import Isomorphism.First.Quartic.Ordinary.Pairs.Read

@[expose] public section

/-!
# The old cover with one additional block point
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful
variable {α : Type} {Γ : Context α} {d D s : α → ℕ}
    {G : α → Type} [∀ i, Group (G i)]

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback

open GI.Bound GI.Faithful.Ordinary
variable {c : Rules} {w e k : ℕ}

open GI.LogSquared.CoreRAM

namespace Job

variable {p r : ℕ} {P : Projections c w} {f : Responses}
    {y : α → Job}

open GI.Quartic.Large.Linear.Engine (Sample)
open GI.Quartic.Large.Linear.Engine.Pairs (points toFull toBase transport project)

theorem full_coset (x : ∀ i, GeneratorCoset (y i).j.cover.group)
    (hn : Num Γ (fun i => (y i).j.degree))
    (hx : Word Γ (fun i => Pullback.coset (y i).j.cover.group.subtype (x i))) :
    Word Γ (fun i => Pullback.coset (y i).sample.t.faithful (Room.copy (x i))) := by
  let z := fun i => Room.copy (x i)
  have base : Word Γ (fun i => Pullback.coset (y i).sample.base (z i)) := by
    apply hx.congr
    intro i
    exact projected_coset (y i).sample.base (Tables.Pair.embed (y i).j.cover.group) (x i)
  have h := transport (fun i => (y i).sample.base) (fun i => (y i).sample.t.faithful)
    (fun i => some (z i)) hn
    (fun e inc g hg => toFull (fun b => (y (e b)).sample) g (hn.weaken inc) hg)
    ((Word.bit Γ true).append base)
  exact h.drop (Num.const Γ 1)

theorem one_relations {X : Type} [Group X] (l : List X) :
    Wreath.kerGenerators 1 l = l.map (Tables.Pair.embed X) := by
  rw [Wreath.kerGenerators,show List.finRange 1 = [0] from rfl,
    List.flatMap_cons,List.flatMap_nil,List.append_nil]
  apply List.map_congr_left
  intro x _
  refine Wreath.ext ?_ rfl
  funext i
  rw [Subsingleton.elim i 0]
  change Pi.mulSingle (M := fun _ : Fin 1 => X) 0 x 0 = x
  simp

theorem full_relations (hy : Reads Γ y) :
    PermList Γ (fun i => (Wreath.kerGenerators 1 (y i).j.cover.relations).map
      (y i).sample.t.faithful) := by
  let x := fun i => (⟨(y i).j.cover.relations,1⟩ : GeneratorCoset (y i).j.cover.group)
  have h := GI.Quartic.OrdinaryRAM.Regular.Rows.Paired.all
    (fun i => (y i).j.cover.group.subtype) (fun i => (y i).j.cover.relations)
    hy.input.n hy.input.relations
  have a := full_coset (y := y) x hy.input.n h
  have b := Pullback.parts (fun i => (y i).sample.t.faithful) (fun i => Room.copy (x i))
    (points (fun i => (y i).sample) hy.input.n) a
  apply Word.congr b.1
  intro i
  exact congrArg (fun l => (Codec.permutation (y i).sample.t.points).list.put
    (l.map (y i).sample.t.faithful)) (one_relations (y i).j.cover.relations).symm

end Job

end GI.LogSquared.Wide.Wire
end
