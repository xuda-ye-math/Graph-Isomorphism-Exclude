module

public import GIReduce.Table.SingleExponential.Products
public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Active.Projector

@[expose] public section

/-!
# A generating list for the complementary alternating action

Fix the retained letters pointwise on the upper group. The initial
generators project onto the full alternating group, so the image of
this stabilizer is precisely the complementary group. Sifting uses the
letter prefix followed by the faithful domain of the upper group.
-/

noncomputable section

namespace GI.SingleExponential

open GI.Service GI.Vector.Coordinates

variable {G X : Type} [Group G] [Fintype X] [DecidableEq X]
    {n : ℕ} (D : Domain G X) (s : List G)
    (π : G →* alternatingGroup (Fin n)) (B : Finset (Fin n))

def fixedLetters : List G :=
  D.ρ.kernelList (RightAction.ofPerm ((alternatingGroup (Fin n)).subtype.comp π)) D.points
    ((List.finRange n).filter fun x => decide (x ∈ B)) s

theorem fixedLetters_eq (hs : listGroup s = ⊤) :
    listGroup (fixedLetters D s π B) = (Alternating.unused B).comap π := by
  let σ := RightAction.ofPerm ((alternatingGroup (Fin n)).subtype.comp π)
  let l := (List.finRange n).filter fun x => decide (x ∈ B)
  have hb := D.ρ.sum_base_of_faithful σ D.points l D.covers D.faithful (listGroup s)
  ext g
  rw [fixedLetters,RightAction.kernelList,GI.Sift.fastPointwise_correct _ _ _ hb,
    hs,Subgroup.mem_comap,Alternating.mem_unused,List.forall_mem_map]
  simp only [Subgroup.mem_top,true_and,l,List.mem_filter,List.mem_finRange,
    decide_eq_true_eq,RightAction.sum_inr,Sum.inr.injEq,σ,RightAction.ofPerm_act,
    MonoidHom.comp_apply,Subgroup.coe_subtype]
  exact forall_congr' fun x => imp_congr_right fun _ =>
    Equiv.Perm.inv_eq_iff_eq.trans eq_comm

theorem fixedLetters_image (hs : listGroup s = ⊤) (hp : Function.Surjective π) :
    listGroup ((fixedLetters D s π B).map π) = Alternating.unused B := by
  rw [listGroup_map,fixedLetters_eq D s π B hs,Subgroup.map_comap_eq_self_of_surjective hp]

end GI.SingleExponential

namespace GI.Vector.Affine.Frame.Chief

open GI.Vector.Coordinates GI.FiniteAlgebra GI.SingleExponential Module

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (main : GI.CFSG.Factors) (i : C.activeSlots)
    (hi : C.needsLetters i) (B : Finset (C.lettersOf i main hi))

def upperLetters : C.upperSection i →* alternatingGroup (C.lettersOf i main hi) :=
  (C.letterModel i main hi).toMonoidHom.comp (C.upperRead i)

theorem upperLetters_onto : Function.Surjective (C.upperLetters main i hi) :=
  (C.letterModel i main hi).surjective.comp (C.upperRead_onto i)

def fixedUpper :=
  fixedLetters (N.numberedDomain.restrict (C.upperSection i)) (C.upperGenerators i)
    (C.upperLetters main i hi) B

theorem fixedUpper_image :
    listGroup ((C.fixedUpper main i hi B).map (C.upperLetters main i hi)) =
      Alternating.unused B :=
  fixedLetters_image _ _ _ _ (C.upperGenerators_top i) (C.upperLetters_onto main i hi)

variable [Nontrivial N.V]

def fixedMatrices :=
  (C.fixedUpper main i hi B).map fun g =>
    (C.activeLift i (C.upperFix i g)).restrictScalars (ZMod p)

theorem fixed_scaled (g : C.upperSection i) :
    Partial.Scaled (C.readActive i) (C.alternatingSlot main i hi).ρ
      (C.upperLetters main i hi g) ((C.activeLift i (C.upperFix i g)).restrictScalars (ZMod p)) :=
  C.lift_permutation main i hi (C.upperFix i g) _ (C.letterPerm_inner i main hi g)

theorem fixed_equalizer :
    Partial.equalizer N.coords.endomorphisms (C.activeAlgebra i)
      (GI.Vector.Affine.Matrix.adjoin N.coords.endomorphisms (C.fixedMatrices main i hi B)) =
        C.complementKernel main i hi B := by
  have h1 : C.readActive i 1 = 1 := by
    rw [readActive,map_one]
    rfl
  refine Partial.equalizer_generated (C.readActive i) (C.alternatingSlot main i hi).ρ
    (C.readActive_mul i) h1 ((C.fixedUpper main i hi B).map (C.upperLetters main i hi))
    (C.fixedMatrices main i hi B) ?_ ?_ (C.readActive_injective i) _ _ _ (C.activeRows_span i) ?_
  · intro X hX
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hX
    exact ⟨_,List.mem_map_of_mem (f := C.upperLetters main i hi) hg,C.fixed_scaled main i hi g⟩
  · intro x hx
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hx
    exact ⟨_,List.mem_map_of_mem hg,C.fixed_scaled main i hi g⟩
  · erw [C.fixedUpper_image main i hi B]
    exact C.complement_cover main i hi B

end GI.Vector.Affine.Frame.Chief
