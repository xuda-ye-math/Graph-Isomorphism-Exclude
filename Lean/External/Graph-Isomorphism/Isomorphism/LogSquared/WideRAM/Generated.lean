module

public import Isomorphism.LogSquared.WideRAM.Sync

@[expose] public section

/-!
# The physical presentation of a restricted square

The two cosets provide the entire list of generators. Numbering their
joint subgroup and forgetting the subtype leave the supplied words
unchanged. This operation needs no group enumeration.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful
variable {α : Type} {Γ : Context α} {d D s : α → ℕ}
    {G : α → Type} [∀ i, Group (G i)]

section
variable {H : Type} [Group H] {k m : ℕ}
    (a b : GeneratorCoset H) (R : Numbered k m H)

theorem gens :
    (numbered a b R).gens.map (numbered a b R).action =
      (letters a).map R.action ++ (letters b).map R.action := by
  change List.map (⇑R.action ∘ ⇑(joint a b).subtype)
    (Service.liftList (joint a b) (letters a ++ letters b) le_rfl) = _
  erw [← List.map_map,Service.liftList_map,List.map_append]

theorem on_left :
    Pullback.coset (numbered a b R).action (left a b) = Pullback.coset R.action a := by
  rw [numbered,Diagonal.compose,left,forget]

theorem on_right :
    Pullback.coset (numbered a b R).action (right a b) = Pullback.coset R.action b := by
  rw [numbered,Diagonal.compose,right,forget]

end

theorem generated (a b : ∀ i, GeneratorCoset (G i)) (R : ∀ i, Numbered (D i) (s i) (G i))
    (hs : Num Γ s)
    (ha : Word Γ (fun i => Pullback.coset (R i).action (a i)))
    (hb : Word Γ (fun i => Pullback.coset (R i).action (b i))) :
    PermList Γ (fun i => (numbered (a i) (b i) (R i)).gens.map
      (numbered (a i) (b i) (R i)).action) := by
  have l := letters_list (fun i => (R i).action) a hs ha
  have r := letters_list (fun i => (R i).action) b hs hb
  exact Word.congr (l.append r) fun i =>
    congrArg (Codec.permutation _).list.put (gens (a i) (b i) (R i)).symm

end GI.LogSquared.Wide.Wire
end
