module

public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Heavy.Alphabet

@[expose] public section

/-!
# The target factor of a transported mark

A table for the covering permutation gives a table for conjugation
on the restricted generators. Compare the image of the source kernel
with each target kernel in the target representation. Distinctness of
the projection kernels makes the successful test unique.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM.Heavy

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine.Height
open GI.Quartic.OrdinaryRAM.Regular.Rows
open GI.Service GI.Abelian.Heavy.Compute.Central GI.Faithful


variable (v : Atom.View) {F D : BoardAt v} (u : Board.Pass F D)

def ByConj (g : Perm v.n) : Prop :=
  ∀ w : F.W, v.act (u.map w).val = g * v.act w.val * g⁻¹

def transported (l : List F.W) : List D.W := l.map u.map

theorem transported_map (l : List F.W) (g : Perm v.n) (h : ByConj v u g) :
    (transported v u l).map (v.restrict D.W).act =
    (l.map (v.restrict F.W).act).map (fun w : Perm v.n => g * w * g⁻¹) := by
  unfold transported
  erw [List.map_map,List.map_map]
  exact List.map_congr_left (fun w _ => h w)

def roots (F : BoardAt v) (a : F.Index) : List F.W :=
  (F.factors.item a).restrict (v.restrict F.W).D F.gens

theorem roots_eq (F : BoardAt v) (a : F.Index) :
    listGroup (roots v F a) = (F.proj a).ker := by
  erw [roots,GI.Height.Compute.Projection.restrict_eq,F.generated,top_inf_eq]

theorem mapped_kernel (a : F.Index) :
    listGroup (transported v u (roots v F a)) = (D.proj (u.move a)).ker := by
  change listGroup ((roots v F a).map u.map.toMonoidHom) = _
  rw [listGroup_map,roots_eq]
  ext w
  obtain ⟨x,rfl⟩ := u.map.surjective w
  change u.map.toMonoidHom x ∈ Subgroup.map u.map.toMonoidHom (F.proj a).ker ↔ _
  rw [Subgroup.mem_map_iff_mem (show Function.Injective u.map.toMonoidHom from u.map.injective),
    MonoidHom.mem_ker,MonoidHom.mem_ker]
  exact (u.move_kernel a x).symm

private theorem same_groups {G T : Type} [Group G] [Group T] (ρ : G →* T)
    (hρ : Function.Injective ρ) (x y : List G) :
    (listGroup (x.map ρ) ≤ listGroup (y.map ρ) ∧ listGroup (y.map ρ) ≤ listGroup (x.map ρ)) ↔
      listGroup x = listGroup y := by
  rw [listGroup_map,listGroup_map,Subgroup.map_le_map_iff_of_injective hρ,
    Subgroup.map_le_map_iff_of_injective hρ,← le_antisymm_iff]

theorem test_move (a : F.Index) (b : D.Index) :
    let l := (transported v u (roots v F a)).map (v.restrict D.W).act
    let r := (roots v D b).map (v.restrict D.W).act
    (listGroup l ≤ listGroup r ∧ listGroup r ≤ listGroup l) ↔ u.move a = b := by
  refine (same_groups (v.restrict D.W).act (v.restrict D.W).faithful
    (transported v u (roots v F a)) (roots v D b)).trans ?_
  change listGroup (transported v u (roots v F a)) = listGroup (roots v D b) ↔ _
  rw [mapped_kernel,roots_eq]
  exact D.factors.injective.eq_iff

def moved (a : F.Index) : F.Atom a →* Perm (Affine.Height.target (D.factors.item (u.move a))).n :=
  (Affine.Height.target (D.factors.item (u.move a))).act.comp (u.iso a).toMonoidHom

theorem moved_map (a : F.Index) :
    (F.atomGens a).map (moved v u a) =
      (transported v u F.gens).map (Affine.Height.action (D.factors.item (u.move a))) := by
  unfold Board.atomGens transported
  erw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro w _
  exact congrArg (Affine.Height.target (D.factors.item (u.move a))).act (u.iso_proj a w)

end GI.Quartic.Large.Linear.Jobs.ChartRAM.Heavy

