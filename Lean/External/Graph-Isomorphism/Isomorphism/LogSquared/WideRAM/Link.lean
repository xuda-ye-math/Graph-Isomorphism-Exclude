module

public import Isomorphism.LogSquared.WideRAM.Extend
public import Isomorphism.First.Quartic.Ordinary.RowReturn.Pull

@[expose] public section

/-!
# Writing a coset paired with all lifts of its second coordinate
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful
variable {α : Type} {Γ : Context α} {d D s : α → ℕ}
    {G : α → Type} [∀ i, Group (G i)]

open GI.Faithful.Linked.Presented.Side (productAction productAction_injective)
open GI.RAM.First.Atom.Pointwise

variable {H : α → Type} [∀ i, Group (H i)] {m n : α → ℕ}
    (u : ∀ i, G i →* Perm (m i)) (v : ∀ i, H i →* Perm (n i))
    (θ : ∀ i, G i →* H i) (l : ∀ i, List (H i)) (x : ∀ i, GeneratorCoset (G i))
    (hm : Num Γ m) (hn : Num Γ n)

include hm hn

theorem graph_word
    (hx : Word Γ (fun i => Pullback.coset (u i) (x i)))
    (ht : Word Γ (fun i => Pullback.coset ((v i).comp (θ i)) (x i))) :
    Word Γ (fun i => Pullback.coset (productAction (u i) (v i))
      ((x i).project ((MonoidHom.id _).prod (θ i)))) := by
  obtain ⟨g,r⟩ := Pullback.parts u x hm hx
  obtain ⟨h,s⟩ := Pullback.parts (fun i => (v i).comp (θ i)) x hn ht
  let t := fun i => (productAction (u i) (v i)).comp ((MonoidHom.id _).prod (θ i))
  have gen := join_list (fun i => (x i).generators) (fun i => u i) (fun i => t i)
    (fun i => (v i).comp (θ i)) hm hn g h
    (fun i z => Lift.left (u i z,v i (θ i z))) (fun i z => Lift.right (u i z,v i (θ i z)))
  have rep : Scan.Table Γ (fun i => t i (x i).rep) :=
    join_table hm hn r s (fun i => Lift.left _) (fun i => Lift.right _)
  exact (Word.append gen rep).congr fun i =>
    projected_coset (productAction (u i) (v i)) ((MonoidHom.id _).prod (θ i)) (x i)

theorem suffix_word (hl : PermList Γ (fun i => (l i).map (v i))) :
    PermList Γ (fun i => (productGenerators ([] : List (G i)) (l i)).map
      (productAction (u i) (v i))) := by
  let k := fun i => (l i).length
  have len : Num Γ k := hl.count.congr fun _ => List.length_map _
  have right := mapped (l := l) (f := fun i => v i) hn hl
  have ident := Scan.Table.identity (hm.liftFin k)
  simp only [productGenerators,List.map_nil,List.nil_append,List.map_map]
  apply Atom.Probe.mapTables (l := l) _ len
  apply join_table (hm.liftFin k) (hn.liftFin k) ident right
  · intro z i
    exact (Lift.left (u z.1 1,v z.1 ((l z.1).get z.2)) i).trans
      (congrArg (fun b : Perm (m z.1) => Fin.castAdd (n z.1) (b i)) (map_one (u z.1)))
  · intro z
    exact Lift.right (u z.1 1,v z.1 ((l z.1).get z.2))

end GI.LogSquared.Wide.Wire
end
