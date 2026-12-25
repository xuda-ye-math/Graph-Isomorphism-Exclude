module

public import GIReduce.Bound.LogSquared.Affine.Kernel
public import GIReduce.Vector.Affine.Descent.Leaf

@[expose] public section

/-!
# One matrix of ordinary transporters

Use the original simple module and the entire acting group for each
entry. The permutation of rows will be imposed once, by the outer
permutation of a diagonal copy in the wreath product.
-/

set_option autoImplicit false
namespace GI.LogSquared.Affine
open GI.Vector.Affine GI.FiniteAlgebra Subgroup
variable {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {x : Job N} {w : x.Seed}

namespace Rows
variable (R : Rows w m)
open GI.FiniteAlgebra.Transport Equiv
variable (L : ∀ v u, LinearAnswer N v u)

def matrix := Vector.ofFn fun i => Vector.ofFn fun j =>
  (L (R.source i) (R.target j)).answer.map (GeneratorCoset.project R.action.toPerm)

abbrev grid : Tables.Grid (Perm (Fin m)) :=
  let b := R.matrix L
  ⟨m,fun i j => (b.get i).get j⟩

theorem cell (i j : Fin m) : (R.grid L).cell i j =
    (L (R.source i) (R.target j)).answer.map (GeneratorCoset.project R.action.toPerm) := by
  change ((R.matrix L)[i.val])[j.val] = _
  rw [matrix,Vector.getElem_ofFn,Vector.getElem_ofFn]

theorem entry (i j : Fin m) :
    Tables.entries (R.grid L).cell i j =
      R.action.toPerm '' {g | N.action.act g (R.source i) = R.target j} := by
  rw [Tables.entries,R.cell,← (L _ _).exact]
  cases (L (R.source i) (R.target j)).answer with
  | none => exact (Set.image_empty _).symm
  | some z => exact z.project_correct _

theorem rectangle : Rectangle (Tables.entries (R.grid L).cell) := by
  intro i i' j j' g h r hg hh hr
  rw [R.entry] at hg hh hr ⊢
  obtain ⟨u,hu,rfl⟩ := hg
  obtain ⟨v,hv,rfl⟩ := hh
  obtain ⟨z,hz,rfl⟩ := hr
  exact ⟨u*v⁻¹*z,N.action.vectors.act_ternary hu hv hz,by rw [map_mul,map_mul,map_inv]⟩

def induce : N.G →* Wreath (Perm (Fin m)) (Fin m) where
  toFun g := ⟨fun _ => R.action.toPerm g,R.action.toPerm g⟩
  map_one' := Wreath.ext (funext fun _ => map_one _) (map_one _)
  map_mul' g h := Wreath.ext (funext fun _ => map_mul _ g h) (map_mul _ g h)

theorem joint (hs : N.action.Simple) (hn : ¬ Principal N.action x.f) (g : N.G) :
    (∀ i, (R.induce g).base i ∈ Tables.entries (R.grid L).cell i
      ((R.induce g).outer⁻¹ i)) ↔ g ∈ x.solutions := by
  rw [← R.all_iff hs]
  apply forall_congr'
  intro i
  change R.action.toPerm g ∈ Tables.entries (R.grid L).cell i ((R.action.toPerm g)⁻¹ i) ↔ _
  rw [R.entry,R.action.inv_toPerm_apply]
  exact ⟨fun ⟨_,h,he⟩ => (R.same hs hn he.symm _).trans h,fun h => ⟨g,h,rfl⟩⟩

end Rows
end GI.LogSquared.Affine
