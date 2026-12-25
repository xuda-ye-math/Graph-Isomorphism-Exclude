module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Send

@[expose] public section

/-!
# Writing a complete short packet

The two lists of rows have the same indices as the supplied generators.
The cover generators, relations and distinguished lifts are independent
inputs. On a direct table call the last two lists are empty.
-/

noncomputable section

namespace GI.Quartic.TableRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.Tables GI.Faithful.Ordinary.Table

variable {α : Type} {Γ : Context α} {d : α → ℕ} {r : ∀ i, Short (d i)}

theorem pairRows (sh : Shape Γ r) (c : ∀ i, GeneratorCoset (r i).Source)
    (hc : Word Γ (fun i => Pullback.coset (r i).onSource (c i))) :
    ShortRead.Rows Γ (fun i => Faithful.Packet.rows ((c i).project (r i).first)) ∧
      ShortRead.Rows Γ (fun i => Faithful.Packet.rows ((c i).project (r i).second)) := by
  let l := fun i => (c i).generators
  let k := fun i => (l i).length
  let p := fun i z => Faithful.Packet.row ((r i).first z)
  let u := fun i z => Faithful.Packet.row ((r i).second z)
  obtain ⟨gs,rep⟩ := Pullback.parts (fun i => (r i).onSource) c sh.degree hc
  have len : Num Γ k := gs.count.congr fun _ => List.length_map _
  have each := mapped (l := l) (f := fun i => (r i).onSource) sh.degree gs
  obtain ⟨top,aux⟩ := components (sh.liftFin k) (fun v => (l v.1).get v.2) each
  obtain ⟨topRep,auxRep⟩ := components sh (fun i => (c i).rep) rep
  simp only [Faithful.Packet.rows,GeneratorCoset.project,List.map_map]
  exact ⟨writeRows l p (fun i => p i (c i).rep) len top topRep,
    writeRows l u (fun i => u i (c i).rep) len aux auxRep⟩

theorem encode (sh : Shape Γ r)
    (gens : PermList Γ (fun i => (r i).J.cover.generators.map (r i).J.cover.group.subtype))
    (rels : PermList Γ (fun i => (r i).J.cover.relations.map (r i).J.cover.group.subtype))
    (lifts : PermList Γ (fun i => (r i).J.cyclicLifts.map (r i).J.cover.group.subtype))
    (small : PermList Γ (fun i => (r i).B.gens.map (r i).B.group.subtype))
    (left : Word Γ (fun i => Pullback.coset (r i).onSource (r i).left))
    (right : Word Γ (fun i => Pullback.coset (r i).onSource (r i).right)) :
    Word Γ (fun i => (r i).encode) := by
  obtain ⟨a,b⟩ := pairRows sh (fun i => (r i).left) left
  obtain ⟨c,e⟩ := pairRows sh (fun i => (r i).right) right
  have h₁ : ShortRead.Packet Γ (fun i => (r i).topQuestion.packet) :=
    ⟨sh.top,sh.blocks,gens,rels,lifts,a,c⟩
  have h₂ : ShortRead.Packet Γ (fun i => (r i).localPacket) :=
    ⟨sh.small,sh.blocks,small,PermList.empty _,PermList.empty _,b,e⟩
  exact h₁.write.append h₂.write

variable {s : α → ℕ} {G : α → Type} [∀ i, Group (G i)]
    (R : ∀ i, Numbered (d i) (s i) (G i)) (w : ∀ i, Question (d i) (G i))

theorem requestWord (sh : Shape Γ (fun i => request (R i) (w i)))
    (gens : PermList Γ (fun i => (R i).gens.map (R i).action))
    (small : PermList Γ (fun i => (w i).extra.gens.map (w i).extra.group.subtype))
    (left : Word Γ (fun i => Pullback.coset
      ((w i).problem.group (addAuxiliary (R i) (w i).extra)).action (w i).problem.left))
    (right : Word Γ (fun i => Pullback.coset
      ((w i).problem.group (addAuxiliary (R i) (w i).extra)).action (w i).problem.right)) :
    Word Γ (fun i => (request (R i) (w i)).encode) := by
  have g : PermList Γ (fun i => (top (R i)).cover.generators.map
      (top (R i)).cover.group.subtype) := by
    apply Word.congr gens
    intro i
    change _ = (Codec.permutation _).list.put
      (((R i).gens.map (R i).action.rangeRestrict).map (R i).action.range.subtype)
    rw [List.map_map]
    rfl
  exact encode sh g (PermList.empty _) (PermList.empty _) small
    (separateCoset R w sh (fun i => (w i).problem.left) left)
    (separateCoset R w sh (fun i => (w i).problem.right) right)

end GI.Quartic.TableRAM
