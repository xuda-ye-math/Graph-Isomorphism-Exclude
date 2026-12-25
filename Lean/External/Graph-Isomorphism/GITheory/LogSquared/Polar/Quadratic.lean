module

public import GITheory.LogSquared.Polar.Representation
public import GITheory.LogSquared.Models.MatrixTables
public import GITheory.Group.Height.Outer.Orthogonal.Levi.Irreducible

@[expose] public section

/-!
# The derived orthogonal tag in the input coordinates

Keep the entire quadratic function for group membership. Its polar form
is used only to bound orbits and to obtain a Witt decomposition.
-/

set_option autoImplicit false
namespace GI.LogSquared.Polar
open Matrix Module GI.Simple.ClassicalBridge GI.ClassicalGroup
open _root_.CFSG.Open
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I] {l m : ℕ}

open GI.Orthogonal QuadraticMap

variable (Q : QuadraticForm F (I → F))

theorem omega_preserves (g : matrixOmega Q) (x : I → F) :
    Q (natural (matrixOmega Q) g x) = Q x := by
  have hg : g.val ∈ matrixIsometries Q := Subgroup.commutator_le_self _ g.property
  rw [← isometries_map,Subgroup.mem_map_equiv] at hg
  exact (mem_group Q _).mp hg x

theorem omega_pair (hr : Q.polarBilin.Nondegenerate) :
    Nonempty (Pairing (natural (matrixOmega Q))) := by
  refine ⟨⟨Q.polarBilin,?_,?_⟩⟩
  · intro x y h
    apply sub_eq_zero.mp
    apply hr.1
    intro z
    rw [map_sub,h,sub_self,LinearMap.zero_apply]
  intro g x y
  rw [polarBilin_apply_apply,polarBilin_apply_apply,polar,polar,← map_add,
    omega_preserves,omega_preserves,omega_preserves]

variable {Z : Type} [AddCommGroup Z] [Module F Z]

theorem convert_orthogonal (R : QuadraticForm F Z) (e : Whole F Z l ≃ₗ[F] (I → F))
    (he : ∀ x, Q (e x) = quadratic R x) :
    (orthogonal (Fin l) R).map (convertMatrix e).toMonoidHom ≤ matrixIsometries Q := by
  rintro _ ⟨g,hg,rfl⟩
  apply Subgroup.subset_closure
  intro x
  obtain ⟨y,rfl⟩ := e.surjective x
  change Q ((convertMatrix e g).val *ᵥ e y) = Q (e y)
  rw [convert_apply,he,he,(mem_orthogonal R g).mp hg]

variable [Finite F]

theorem omega_model (hr : Q.polarBilin.Nondegenerate) (hm : 9 ≤ Nat.card I) :
    Model (matrixOmega Q) := by
  refine ⟨omega_pair Q hr,?_⟩
  let k := (Nat.card I - 1)/2
  have hd : finrank F (I → F) = Nat.card I := by rw [finrank_pi,Nat.card_eq_fintype_card]
  obtain ⟨W,_,_,_,R,e,_,_,he⟩ := GI.Orthogonal.split
    (GI.Height.OuterBudget.Quad.Levi.radical hr) k (by unfold k; omega)
  apply realize e (by unfold k; omega) (by unfold k; omega) (RingEquiv.refl F) (-1)
    (fun _ => rfl)
  apply ((orthogonal_inside R).derived (by unfold k; omega : 4 ≤ k)).enlarge
  apply Subgroup.map_le_iff_le_comap.mp
  rw [Subgroup.map_commutator]
  exact Subgroup.commutator_mono (convert_orthogonal Q R e he) (convert_orthogonal Q R e he)

theorem quadratic_model (A : Matrix (Fin m) (Fin m) F)
    (hr : (Models.quadratic A).polarBilin.Nondegenerate) (hm : 9 ≤ m) :
    Model (matrixOmega (Models.value A)) := by
  rw [Models.omega_value]
  exact omega_model _ hr (by rwa [Nat.card_fin])

end GI.LogSquared.Polar
