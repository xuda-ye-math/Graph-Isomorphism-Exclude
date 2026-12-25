module

public import GIReduce.Algebra.Finite.ProjectiveRows
public import GIReduce.Algebra.Finite.ScalarRestriction
public import GIReduce.Auxiliary.Input

@[expose] public section

/-!
# Conjugating a projective span action while leaving unit corrections on the output
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module MulOpposite
namespace SpanField
variable {F S V C : Type} [Field F] [Group S] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (D : Context F S V C)

open ProjectiveRight

def onEnd : Context F S (End F V) C where
  action := {
    act := fun g => (D.action.act g).conj
    act_mul := fun g h => ⟨1,fun T => by
      rw [Units.val_one,one_smul]
      exact D.action.conj_mul g h T⟩ }
  one := D.action.conjugation.act_one
  commutes g T c := by
    apply LinearMap.ext
    intro v
    exact D.commutes g (T ((D.action.act g).symm v)) c

theorem move_value (g : S) (c : Cˣ) (T : End F V) (v : V) :
    (onEnd D).move g c T (D.action.act g v) = D.move g c (T v) := by
  change op c.val • ((D.action.act g).conj T (D.action.act g v)) = _
  rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]
  rfl

theorem corrected (U : Submodule F V) (g : S) (c : Cˣ) :
    (intoSpace U).map ((onEnd D).move g c).toLinearMap =
      intoSpace (U.map (D.move g c).toLinearMap) := by
  ext T
  obtain ⟨T,rfl⟩ := ((onEnd D).move g c).surjective T
  rw [Submodule.mem_map_equiv]
  simp only [LinearEquiv.symm_apply_apply]
  constructor
  · intro ht v
    obtain ⟨x,rfl⟩ := (D.action.act g).surjective v
    exact ⟨T x,ht x,(move_value D g c T x).symm⟩
  intro ht x
  have hx := ht (D.action.act g x)
  rw [move_value] at hx
  obtain ⟨v,hv,he⟩ := hx
  exact (D.move g c).injective he ▸ hv

theorem onEnd_iff (U W : Submodule F V) (g : S) :
    (onEnd D).aligns (intoSpace U) (intoSpace W) g ↔ D.aligns U W g := by
  unfold Context.aligns
  exact exists_congr (fun c => by rw [corrected,intoSpace_injective.eq_iff])

end SpanField

end Mixed
end GI.LogSquared.Positions
end

