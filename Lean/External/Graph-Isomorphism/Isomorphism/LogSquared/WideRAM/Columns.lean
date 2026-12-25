module

public import Isomorphism.LogSquared.WideRAM.Link

@[expose] public section

/-!
# Projection and reconstruction for unequal permutation degrees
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

theorem unequal_first_word (z : ∀ i, GeneratorCoset (G i × H i))
    (hz : Word Γ (fun i => Pullback.coset (productAction (u i) (v i)) (z i))) :
    Word Γ (fun i => Pullback.coset (u i) ((z i).project (MonoidHom.fst _ _))) := by
  obtain ⟨gs,rep⟩ := Pullback.parts (fun i => productAction (u i) (v i)) z (hm.add hn) hz
  let a := fun i => (u i).comp (MonoidHom.fst (G i) (H i))
  have h := left_list (fun i => (z i).generators) (fun i => a i)
    (fun i => productAction (u i) (v i)) hm hn gs
    (fun i g => Lift.left (u i g.1,v i g.2))
  have r := left_table (p := fun i => a i (z i).rep) (m := n) hm rep
    (fun i => Lift.left (u i (z i).rep.1,v i (z i).rep.2))
  exact (Word.append h r).congr fun i => projected_coset (u i) (MonoidHom.fst (G i) (H i)) (z i)

theorem coupled_word
    (hl : PermList Γ (fun i => (l i).map (v i)))
    (hx : Word Γ (fun i => Pullback.coset (u i) (x i)))
    (ht : Word Γ (fun i => Pullback.coset ((v i).comp (θ i)) (x i))) :
    Word Γ (fun i => Pullback.coset (productAction (u i) (v i))
      (Change.paired (θ i) (l i) (x i))) :=
  close_word (fun i => productAction (u i) (v i))
    (fun i => productGenerators ([] : List (G i)) (l i))
    (fun i => (x i).project ((MonoidHom.id _).prod (θ i))) (hm.add hn)
    (suffix_word u v l hm hn hl) (graph_word u v θ x hm hn hx ht)

omit hm in
theorem second_word_of_graph
    (hl : PermList Γ (fun i => (l i).map (v i)))
    (ht : Word Γ (fun i => Pullback.coset ((v i).comp (θ i)) (x i))) :
    Word Γ (fun i => Pullback.coset ((v i).comp (MonoidHom.snd _ _))
      (Change.paired (θ i) (l i) (x i))) := by
  have h := close_word v l (fun i => (x i).project (θ i)) hn hl
    (ht.congr fun i => projected_coset (v i) (θ i) (x i))
  apply h.congr
  intro i
  simp only [Pullback.coset,GeneratorCoset.project,Change.paired,Change.close,
    productGenerators,List.map_nil,List.nil_append,List.map_append,List.map_map]
  rfl

end GI.LogSquared.Wide.Wire
end
