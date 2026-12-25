module

public import Isomorphism.LogSquared.WideRAM.Generated
public import Isomorphism.First.Alternative.Short.Number.Program
public import Isomorphism.First.Alternative.Short.Compress.Visible
public import Isomorphism.First.Alternative.Short.Compress.Reply

@[expose] public section

/-!
# The first pass restricted to the letters of the two cosets

The denominator list is already inside the generated subgroup. Its
numbered word therefore survives restriction, even when the ambient
action does not have the original composition bound.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful
variable {α : Type} {Γ : Context α} {d D s : α → ℕ}
    {G : α → Type} [∀ i, Group (G i)]

section
variable {H K : Type} [Group H] [Group K] {k m : ℕ}
    (a b : GeneratorCoset H) (R : Numbered k m H) (μ : H →* K)
    (rels : List H) (hr : listGroup rels = μ.ker) (ha : μ.ker ≤ listGroup a.generators)

theorem relations :
    (denominator a b μ rels hr ha).map (numbered a b R).action = rels.map R.action := by
  change List.map (⇑R.action ∘ ⇑(joint a b).subtype) (denominator a b μ rels hr ha) = _
  rw [← List.map_map,denominator,Service.liftList_map]

end

variable {r : ∀ i, Short (D i)} (h : ∀ i, Admissible (r i) (d i))

theorem first_word (hw : Word Γ (fun i => (r i).encode)) :
    Word Γ (fun i => (first (r i) (h i)).payload.encode) := by
  obtain ⟨t,l⟩ := parseShort (r := r) hw
  have hs := shape (r := r) t l
  let a := fun i => (r i).left
  let b := fun i => (r i).right
  let R := fun i => (r i).numbered
  let U := fun i => numbered (a i) (b i) (R i)
  let L := fun i => denominator (a i) (b i) (r i).collapse (r i).relations
    (r i).relations_spec (r i).left_full
  have wa := hs.coset a t.left l.left
  have wb := hs.coset b t.right l.right
  have gs := generated a b R hs.degree wa wb
  have rs : PermList Γ (fun i => (L i).map (U i).action) := by
    apply Word.congr (ShortRead.relations hs t)
    intro i
    exact congrArg (Codec.permutation _).list.put
      (relations (a i) (b i) (R i) _ _ (r i).relations_spec (r i).left_full).symm
  have leftWord := wa.congr fun i => (on_left (a i) (b i) (R i)).symm
  have rightWord := wb.congr fun i => (on_right (a i) (b i) (R i)).symm
  let p := fun i => Payload.mk (r i).sourceDegree ((U i).gens.map (U i).action,
    (L i).map (U i).action,(left (a i) (b i)).project (U i).action,
    (right (a i) (b i)).project (U i).action)
  have raw : Word Γ (fun i => (p i).encode) :=
    hs.degree.put.append (Word.append gs (Word.append rs (leftWord.append rightWord)))
  exact (First.FourLists.fields p raw).congr fun i => congrArg Payload.encode
    (First.FourLists.internal (U i) (visible (a i) (b i) (r i).collapse) (L i)
      (generates _ _ _ _ (r i).relations_spec (r i).left_full) (first_class (r i) (h i))
      (left (a i) (b i)) (right (a i) (b i))
      (visible_full _ _ _ (r i).left_full (r i).right_full).1
      (visible_full _ _ _ (r i).left_full (r i).right_full).2)

end GI.LogSquared.Wide.Wire
end
