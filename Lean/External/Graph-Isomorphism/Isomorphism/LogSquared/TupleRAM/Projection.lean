module

public import Isomorphism.LogSquared.ClassRAM.Kept
public import GIReduce.LogSquared.Tables.PairProject

@[expose] public section

/-! # Strict links after projecting to the quotient -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.TuplePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open CosetPlay Star.Residual
variable {T G X : Type} [Group T] [DecidableEq T] [Group G] [DecidableEq X]
    {B E n m : ℕ} (D : Star.Listing T) (A : Star.Listing G) (φ : G →* T)
    (ho : Function.Surjective φ) (τ : RightAction G (Fin n)) (i : Fin n) (σ : RightAction G X)

def imageLink (a : Link G) : Link T :=
  ⟨a.low.image A φ,a.high.image A φ,Subgroup.map_mono a.le⟩

def strict (a : Link T) : Bool := decide ((a.low.points D).length ≠ (a.high.points D).length)

abbrev projected {S : Star.Node G} (C : Star.Chain B S) :=
  links (Star.projectChain D A φ ho C)

include ho

theorem projected_cast {S U : Star.Node G} (h : U = S) (C : Star.Chain B U) :
    projected D A φ ho (h ▸ C : Star.Chain B S) = projected D A φ ho C := by
  subst S
  rfl

theorem projected_full {S : Star.Node G} (h : S.group = ⊤) :
    projected D A φ ho (B := B) (.full S h) = [] := by
  unfold projected Star.projectChain
  simp only [Star.append]
  exact (ClassPlay.cast_links _ _)

theorem projected_step {S U : Star.Node G} (h : S.group ≤ U.group)
    (hw : S.group.relIndex U.group ≤ B) (C : Star.Chain B U) :
    projected D A φ ho (Star.extend A h hw C) =
      let a := imageLink A φ ⟨S,U,h⟩
      if strict D a then a :: projected D A φ ho C else projected D A φ ho C := by
  have := A.finite
  unfold Star.extend
  split
  · next e =>
    have he := h.eq_or_lt.resolve_right fun hl => (S.decreases A U hl).ne e.symm
    have eq : S = U := Star.Node.equal he
    rw [projected_cast]
    subst U
    simp [strict,imageLink]
  simp only [projected,Star.projectChain,Star.append,strict,imageLink]
  erw [ClassPlay.extend_links]
  split <;> rename_i e <;> simp [e]

end GI.LogSquared.Wide.Wire.TuplePlay
end
