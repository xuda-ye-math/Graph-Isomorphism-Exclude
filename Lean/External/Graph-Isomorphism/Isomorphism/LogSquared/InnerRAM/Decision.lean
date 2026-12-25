module

public import Isomorphism.LogSquared.InnerRAM.Evaluate
public import Isomorphism.LogSquared.InnerRAM.Translate

@[expose] public section

/-! # Testing inner action in an arbitrary simple section -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.InnerRAM

open GI.LogSquared.QuotientChief GI.RAM.First.Atom GI.Tables
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical



variable {m : ℕ} {c : Cover (Fin m)} [IsSimpleGroup c.denote]

variable (F : Morphism c c)

def model : Test where
  a := w c
  simple := (identify c).isSimpleGroup
  s := generators c
  generated := generated c
  change x := coord c (F.forward (pull c x))

def induced :=
  ((identify c).symm.toMonoidHom.comp F.map).comp (identify c).toMonoidHom

theorem identifies (g : c.group) : identify c (coord c g) = c.project g :=
  (identify c).apply_symm_apply _

theorem induced_at (x : (w c).G) : (model F).change x = induced F x := by
  apply (identify c).injective
  change identify c (coord c (F.forward (pull c x))) =
    identify c ((identify c).symm (F.map (identify c x)))
  erw [identifies,F.maps,← identifies (c := c) (pull c x),pulled,MulEquiv.apply_symm_apply]

def Implements (a : c.denote) := ∀ t, F.map t = a⁻¹ * t * a

theorem iff_solves (g : (w c).G) :
    (model F).solves g ↔ Implements F (identify c g) := by
  constructor
  · intro h x
    obtain ⟨y,rfl⟩ := (identify c).surjective x
    have e := congrArg (identify c) (h y)
    erw [induced_at] at e
    change identify c ((identify c).symm (F.map (identify c y))) =
      identify c (g⁻¹ * y * g) at e
    erw [MulEquiv.apply_symm_apply,map_mul,map_mul,map_inv] at e
    exact e
  intro h x
  let y : (w c).G := x
  change (model F).change y = g⁻¹ * y * g
  erw [induced_at]
  apply (identify c).injective
  change identify c ((identify c).symm (F.map (identify c y))) =
    identify c (g⁻¹ * y * g)
  erw [MulEquiv.apply_symm_apply,h,map_mul,map_mul,map_inv]

def representative : c.group := pull c (model F).result
def inner : Prop := (model F).found ≠ none

theorem genuine (h : inner F) : Implements F (c.project (representative F)) := by
  obtain ⟨g,hg⟩ := Option.ne_none_iff_exists'.mp h
  erw [representative,← identifies,pulled,← iff_solves,Test.result,hg]
  exact (model F).equality (induced F) (induced_at F) hg

theorem succeeds : inner F ↔ ∃ x, Implements F x := by
  refine ⟨fun h => ⟨_,genuine F h⟩,?_⟩
  rintro ⟨x,h⟩
  obtain ⟨g,rfl⟩ := (identify c).surjective x
  exact Option.ne_none_iff_exists'.mpr ((model F).success ((iff_solves F g).mpr h))

end GI.LogSquared.InnerRAM
end
