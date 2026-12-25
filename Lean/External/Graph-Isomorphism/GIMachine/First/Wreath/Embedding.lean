module

public import GIMachine.First.Wreath.Coordinates
public import GIMachine.First.Meet.Generators
public import GIMachine.First.Compress.Interface

@[expose] public section

/-!
# Numbering commutes with the empty auxiliary factor

The projection identities preserve the full order of all three
generator lists in a wreath request. The top generators include
the identity swaps on identical block indices.
-/

namespace GI.RAM.First.Blocks

open GI.Tables GI.Faithful

variable {G : Type} [Group G] {d s q : ℕ}

theorem single_forget (d : ℕ) (i : Fin q) (g : G) :
    forget d q G (Wreath.singleMap _ (Fin q) i (MonoidHom.inl G (noExtra d).group g)) =
      Wreath.singleMap G _ i g := by
  refine Wreath.ext ?_ rfl
  funext j
  change (Pi.mulSingle (M := fun _ => G × (noExtra d).group) i
    (MonoidHom.inl G (noExtra d).group g) j).1 = Pi.mulSingle (M := fun _ => G) i g j
  by_cases h : j = i
  · subst j
    rw [Pi.mulSingle_eq_same,Pi.mulSingle_eq_same]
    rfl
  · rw [Pi.mulSingle_eq_of_ne h,Pi.mulSingle_eq_of_ne h]
    rfl

theorem generators_forget (R : Numbered d s G) (q : ℕ) :
    (Wreath.generators q (addAuxiliary R (noExtra d)).gens).map (forget d q G) =
      Wreath.generators q R.gens := by
  change (Wreath.generators q (productGenerators R.gens ([] : List (noExtra d).group))).map
    (forget d q G) = _
  rw [productGenerators,List.map_nil,List.append_nil,Wreath.generators,Wreath.generators,
    List.map_flatMap]
  apply congrArg (fun f => (List.finRange q).flatMap f)
  funext i
  simp only [List.map_append,List.map_map]
  have e : (forget d q G) ∘ ((Wreath.singleMap _ (Fin q) i) ∘
      (MonoidHom.inl G (noExtra d).group)) = Wreath.singleMap G (Fin q) i :=
    funext (single_forget d i)
  rw [e]
  rfl

def action (R : Numbered d s G) (q : ℕ) : Source d q G →* Perm (q+q*s) :=
  (number R q).comp (forget d q G)

theorem action_eq (R : Numbered d s G) (q : ℕ) :
    enlarged R q = action R q :=
  MonoidHom.ext (enlarged_eq R)

theorem ambient_eq (R : Numbered d s G) (q : ℕ) :
    (Wreath.generators q (addAuxiliary R (noExtra d)).gens).map (action R q) =
      (Wreath.generators q R.gens).map (number R q) := by
  rw [← generators_forget R q,List.map_map]
  rfl

theorem coset_eq (R : Numbered d s G) (z : GeneratorCoset (Wreath G (Fin q))) :
    (z.project (includeBase d q G)).project (action R q) = z.project (number R q) := by
  rw [Meet.project_twice]
  rfl

def packet (R : Numbered d s G) (a b : GeneratorCoset (Wreath G (Fin q))) :=
  Compress.raw ((Wreath.generators q R.gens).map (number R q))
    (a.project (number R q)) (b.project (number R q))

theorem packet_eq (R : Numbered d s G) (a b : GeneratorCoset (Wreath G (Fin q))) :
    Compress.raw ((Wreath.generators q (addAuxiliary R (noExtra d)).gens).map (enlarged R q))
      ((a.project (includeBase d q G)).project (enlarged R q))
      ((b.project (includeBase d q G)).project (enlarged R q)) = packet R a b := by
  erw [action_eq R q]
  change Compress.raw
    ((Wreath.generators q (addAuxiliary R (noExtra d)).gens).map (action R q))
    ((a.project (includeBase d q G)).project (action R q))
    ((b.project (includeBase d q G)).project (action R q)) = _
  rw [ambient_eq,coset_eq,coset_eq]
  rfl

end GI.RAM.First.Blocks
