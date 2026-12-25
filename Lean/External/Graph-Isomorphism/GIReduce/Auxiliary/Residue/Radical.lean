module

public import GITheory.Auxiliary.Residue.Necessary
public import GIReduce.Auxiliary.Residue.Answer
public import GIReduce.Algebra.Finite.Radical

@[expose] public section

/-!
# Detecting the radical and computing its image

Use the radical basis over the original field. The image is spanned
by applying each basis operator to each vector in the supplied basis.
The resulting row list has length at most the ambient dimension times
the dimension of the generated algebra.
-/

noncomputable section

namespace GI.Auxiliary.Residue.Radical

open Module GI.FiniteAlgebra

variable {F : Type*} [Field F]
variable {W X : Type*} [AddCommGroup W] [Module F W] [AddCommGroup X] [Module F X]
variable (T : Subalgebra F (End F W)) (U : Subalgebra F (End F X))

variable {p k n m : ℕ} [Fact p.Prime] [DecidableEq F] [Algebra (ZMod p) F]
  (d : Basis (Fin k) (ZMod p) F) (a : Basis (Fin n) F T) (w : Basis (Fin m) F W)

def basis : List T := by
  let : Algebra (ZMod p) T := Algebra.compHom T (algebraMap (ZMod p) F)
  let : IsScalarTower (ZMod p) F T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact GI.FiniteAlgebra.Radical.radicalBasis d a

theorem correct :
    (basis T d a).length ≤ n ∧
    rowSpan F (basis T d a) = (Ring.jacobson T).restrictScalars F := by
  let : Algebra (ZMod p) T := Algebra.compHom T (algebraMap (ZMod p) F)
  let : IsScalarTower (ZMod p) F T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h := GI.FiniteAlgebra.Radical.radicalBasis_correct d a
  exact ⟨h.1,h.2.2⟩

def images (ls : List T) := (ls ×ˢ List.finRange m).map fun z => z.1.val (w z.2)

omit [DecidableEq F] in
theorem length (ls : List T) : (images T w ls).length = ls.length * m := by
  simp only [images,List.length_map,List.length_product,List.length_finRange]

omit [DecidableEq F] in
theorem image_span {ls : List T} (h : rowSpan F ls = (Ring.jacobson T).restrictScalars F) :
    rowSpan F (images T w ls) = space T := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ hx
    obtain ⟨⟨t,i⟩,hp,rfl⟩ := List.mem_map.mp hx
    exact element T t (h.le (row_mem (List.mem_product.mp hp).1)) _
  intro x hx
  refine Submodule.smul_induction_on (p := fun y => y ∈ rowSpan F (images T w ls))
    (show x ∈ Ring.jacobson T • (⊤ : Submodule T W) from hx) ?_ (fun _ _ => Submodule.add_mem _)
  intro t ht v _
  let L := rowSpan F (images T w ls)
  let ev := (LinearMap.applyₗ (R := F) (M₂ := W) v).comp T.val.toLinearMap
  have hm : rowSpan F ls ≤ L.comap ev := by
    apply Submodule.span_le.mpr
    intro b hb
    have hl : rowSpan F ((List.finRange m).map w) ≤ L.comap b.val := by
      apply Submodule.span_le.mpr
      rintro y hy
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
      exact row_mem (List.mem_map.mpr ⟨(b,i),List.mem_product.mpr ⟨hb,hi⟩,rfl⟩)
    exact hl ((rowSpan_basis w).ge (Submodule.mem_top (x := v)))
  exact hm (h.ge ht)

end GI.Auxiliary.Residue.Radical
