module

public import GIMachine.Quartic.Affine.Advance.Code

@[expose] public section

/-!
# Letter projections and the ordered sum of two packets

We compare the presentation on numbered fibers with the original
coordinatewise permutations before constructing the RAM rows.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.Quartic.Aligned.Common
open GI.FiniteAlgebra.Transport

namespace BundleCode

variable (A B : Bundle)

def perm (x : A.Product) : Perm A.count := A.letters.perm (A.present x)

theorem at_point (x : A.Product) (i : A.I) (j : Fin (A.width i)) :
    perm A x (A.point ⟨i,j⟩) = A.point ⟨i,(x i).val j⟩ := by
  have he : A.relabel (A.present x) = (fun i => (A.blockEquiv i).altCongrHom (x i)) :=
    A.relabel.apply_symm_apply _
  have h : A.present x (A.label i) = (A.blockEquiv i).altCongrHom (x i) :=
    congrFun he i
  change A.letters.move (A.present x) ((A.blockEquiv i) j).val = _
  refine (A.letters.move_block (A.present x) (i := A.label i) ((A.blockEquiv i) j)).trans ?_
  rw [h]
  change ((A.blockEquiv i) ((x i).val ((A.blockEquiv i).symm ((A.blockEquiv i) j)))).val = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem perm_one : perm A 1 = 1 := by
  unfold perm
  rw [map_one]
  rfl

theorem point_left (i : A.I) (j : Fin (A.width i)) :
    (A.sum B).point ⟨.inl i,j⟩ = Fin.castAdd B.count (A.point ⟨i,j⟩) :=
  finSumFinEquiv_apply_left _

theorem point_right (i : B.I) (j : Fin (B.width i)) :
    (A.sum B).point ⟨.inr i,j⟩ = Fin.natAdd A.count (B.point ⟨i,j⟩) :=
  finSumFinEquiv_apply_right _

theorem color_point (i : A.I) (j : Fin (A.width i)) :
    A.color (A.point ⟨i,j⟩) = A.label i := by
  rw [Bundle.color,Equiv.symm_apply_apply]

theorem color_left (j : Fin A.count) :
    (A.sum B).color (Fin.castAdd B.count j) = Fin.castAdd B.colors (A.color j) := by
  obtain ⟨⟨i,j⟩,rfl⟩ := A.point.surjective j
  erw [← point_left,color_point,color_point]
  exact finSumFinEquiv_apply_left _

theorem color_right (j : Fin B.count) :
    (A.sum B).color (Fin.natAdd A.count j) = Fin.natAdd A.colors (B.color j) := by
  obtain ⟨⟨i,j⟩,rfl⟩ := B.point.surjective j
  erw [← point_right,color_point,color_point]
  exact finSumFinEquiv_apply_right _

theorem left (x : A.Product) (y : B.Product) (j : Fin A.count) :
    perm (A.sum B) ((A.split B).symm (x,y)) (Fin.castAdd B.count j) =
      Fin.castAdd B.count (perm A x j) := by
  obtain ⟨⟨i,j⟩,rfl⟩ := A.point.surjective j
  erw [← point_left,at_point,at_point]
  exact point_left A B i ((x i).val j)

theorem right (x : A.Product) (y : B.Product) (j : Fin B.count) :
    perm (A.sum B) ((A.split B).symm (x,y)) (Fin.natAdd A.count j) =
      Fin.natAdd A.count (perm B y j) := by
  obtain ⟨⟨i,j⟩,rfl⟩ := B.point.surjective j
  erw [← point_right,at_point,at_point]
  exact point_right A B i ((y i).val j)

end BundleCode

open scoped Classical

def reading {G : Type} [Group G] (A : Payload G) (g : G) : Perm A.letters.count :=
  if h : g ∈ A.support then BundleCode.perm A.letters (A.read ⟨g,h⟩) else 1

theorem reading_inside {G : Type} [Group G] (A : Payload G) {g : G} (h : g ∈ A.support) :
    reading A g = BundleCode.perm A.letters (A.read ⟨g,h⟩) :=
  dite_eq_left h

theorem reading_hidden {G : Type} [Group G] (A : Payload G) {g : G} (h : g ∈ A.invisible) :
    reading A g = 1 := by
  obtain ⟨hs,he⟩ := A.hidden.mp h
  rw [reading_inside A hs,he,BundleCode.perm_one]

variable {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} (u : M.G →* Perm m)
    {K : M.NormalNode} {a R : ℕ}

theorem cover_letters (A : M.Packet K) :
    A.cover.input.generators.map A.cover.letters.perm =
      A.chosen.gens.map (reading A.data) := by
  change ((asMembers A.cover.H A.cover.gens rfl).map A.cover.project).map A.cover.letters.perm = _
  rw [asMembers,List.map_map,List.map_map]
  refine Eq.trans ?_ (List.attach_map_val (l := A.chosen.gens) (f := reading A.data))
  apply List.map_congr_left
  intro z _
  exact (reading_inside A.data
    (A.inside (A.chosen.generated.le (Subgroup.subset_closure z.property)))).symm

end GI.RAM.First.Quartic.Inflation.Affine.Principal
