module

public import GIReduce.Vector.Homogeneous.Quartic.Cyclic.Projection
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Radical.Run

@[expose] public section

/-!
# Running the projected radical algorithm on a centralizer

Its identity test uses only the original linear action on the kernel.
-/

namespace GI.Vector.Homogeneous.Relative.CoreSearch

open GI.Quartic GI.Service Subgroup GI.Vector.Homogeneous.Relative.CoreRows
open GI.Vector.Homogeneous.Terminal.Radical

variable {p d u w t : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {A : Relative N u w t} {E : Subgroup A.top.ker}

variable [DecidableEq P] (s : A.CoreSearch)

def radical (l : A.CoreRows (centralizer (s.E : Set A.top.ker))) : A.CoreRadical s.E := by
  let _ := A.kernelEq
  let f := CoreRows.read A s.E
  let test := fun x : H A s.E => decide ((f x).val = 1)
  have ht (x : H A s.E) : test x ↔ f x = 1 := by
    rw [show test x = decide ((f x).val = 1) from rfl,decide_eq_true_eq]
    exact ⟨fun he => Subtype.ext he,fun he => by rw [he]; rfl⟩
  let a := compute (N.domain.restrict (H A s.E)) f (CoreRows.onto A)
    (A.root_class.subgroup _) (fullList _ l.gens l.generated) (fullList_eq _ _ _) test ht
  exact radicalRows a s.stage

end GI.Vector.Homogeneous.Relative.CoreSearch
