module

public import GITheory.Auxiliary.Residue.Images
public import GITheory.Position.Batches.Recursive

@[expose] public section

/-!
# A diagonal graph for two independent corrections

The action uses the full product algebra, so the units are obtained
before applying the quotient maps. Neither representation of the
coefficient algebra has to be faithful.
-/

noncomputable section

namespace GI.Auxiliary.Residue.Diagonal

open Module GI.FiniteAlgebra MulOpposite

variable {F W : Type*} [Field F] [Ring W] [Algebra F W]
variable {A : Type*} [Ring A] [Algebra F A]
variable {B : Type*} [Ring B] [Algebra F B]

variable (f : A →ₐ[F] W) (g : B →ₐ[F] W)

def line (F : Type*) [Field F] [Algebra F W] (z : W) : W →ₗ[F] W × W :=
  LinearMap.id.prod (LinearMap.mulRight F z)

theorem line_iff (z x y : W) : (x,y) ∈ (line F z).range ↔ x*z = y := by
  constructor
  · rintro ⟨t,h⟩
    have e : t = x := congrArg Prod.fst h
    subst t
    exact congrArg Prod.snd h
  · exact fun h => ⟨x,Prod.ext rfl h⟩

def action : (A × B)ᵐᵒᵖ →ₐ[F] End F (W × W) :=
  (show (W × W)ᵐᵒᵖ →ₐ[F] End F (W × W) from Algebra.lsmul F F (W × W)).comp (AlgHom.op (f.prodMap g))

def first (u : (A × B)ˣ) := Units.map (MonoidHom.fst A B) u

def second (u : (A × B)ˣ) := Units.map (MonoidHom.snd A B) u

def both (a : Aˣ) (b : Bˣ) : (A × B)ˣ :=
  ⟨(a.val,b.val),((a⁻¹).val,(b⁻¹).val),Prod.ext a.mul_inv b.mul_inv,Prod.ext a.inv_mul b.inv_mul⟩

theorem moves (z : W) (u : (A × B)ˣ) :
    (line F (1 : W)).range.map (action f g (op u.val)) = (line F z).range ↔
      f (first u).val * z = g (second u).val := by
  constructor
  · intro h
    have he : ((1 : W),1) ∈ (line F (1 : W)).range := (line_iff _ _ _).mpr (mul_one _)
    have hm := h.le (Submodule.mem_map_of_mem (f := action f g (op u.val)) he)
    change (1*f (first u).val,1*g (second u).val) ∈ _ at hm
    rw [one_mul,one_mul,line_iff] at hm
    exact hm
  · intro h
    refine le_antisymm ?_ ?_
    · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
      apply (line_iff _ (x*f (first u).val) (x*1*g (second u).val)).mpr
      rw [mul_assoc,h,mul_one]
    · rintro _ ⟨x,rfl⟩
      let y := x * f ((first u)⁻¹).val
      have he : y*f (first u).val = x := by
        dsimp [y]
        rw [mul_assoc,← map_mul,Units.inv_mul,map_one,mul_one]
      refine ⟨(y,y),(line_iff _ _ _).mpr (mul_one _),Prod.ext he ?_⟩
      change y*g (second u).val = x*z
      rw [← h,← mul_assoc,he]

end GI.Auxiliary.Residue.Diagonal
