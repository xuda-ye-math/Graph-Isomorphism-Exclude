module

public import Isomorphism.LogSquared.WideRAM.Flags
public import Isomorphism.First.Alternative.Short.Compress.Read
public import GIMachine.First.Image.Membership
public import GIMachine.First.Labels.Transform
public import GIReduce.Bound.Ordinary.Trivial

@[expose] public section

/-!
# Reading the first branch directly from a whole-frame packet

Both lists used by the test are part of the payload. In a whole frame
the generators of the top kernel are exactly the ambient generators.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful
variable {α : Type} {Γ : Context α} {d D s : α → ℕ}
    {G : α → Type} [∀ i, Group (G i)]

open GI.Bound GI.Faithful.Ordinary
variable {c : Rules} {w e k : ℕ}

variable {j : ∀ i, Internal (d i)}

theorem pure_num (F : ∀ i, Frame (j i))
    (hs : Num Γ (fun i => (j i).degree))
    (gen : PermList Γ (fun i => (F i).generators.map (j i).cover.group.subtype))
    (rel : PermList Γ (fun i => (j i).cover.relations.map (j i).cover.group.subtype)) :
    Num Γ (fun i => bit (Origin.pureTest (F i) = true)) :=
  (gen.included rel hs).congr fun i => congrArg bit (propext (pure_flag (F i)))

theorem cover_data (hw : Word Γ (fun i => (j i).payload.encode)) :
    Num Γ (fun i => (j i).degree) ∧
    PermList Γ (fun i => (j i).cover.generators.map (j i).cover.group.subtype) ∧
    PermList Γ (fun i => (j i).cover.relations.map (j i).cover.group.subtype) := by
  obtain ⟨hs,h⟩ := Labels.readNat (n := fun i => (j i).degree)
    (x := fun i => (Payload.bodyCodec _).put (j i).payload.data) hw
  obtain ⟨gen,h⟩ := First.FourLists.split_list hs (fun i => (j i).payload.data.1)
    (fun i => (((Codec.permutation (j i).degree).list).pair
      ((Payload.cosetCodec _).pair (Payload.cosetCodec _))).put (j i).payload.data.2) h
  obtain ⟨rel,_⟩ := First.FourLists.split_list hs (fun i => (j i).payload.data.2.1)
    (fun i => ((Payload.cosetCodec _).pair (Payload.cosetCodec _)).put (j i).payload.data.2.2) h
  exact ⟨hs,gen,rel⟩

theorem whole_num (hw : Word Γ (fun i => (j i).payload.encode)) :
    Num Γ (fun i => bit (Origin.pureTest (whole (j i)) = true)) := by
  obtain ⟨hs,gen,rel⟩ := cover_data (j := j) hw
  exact pure_num (j := j) (fun i => whole (j i)) hs gen rel

end GI.LogSquared.Wide.Wire
end
