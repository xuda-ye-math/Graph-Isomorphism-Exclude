module

public import GITheory.LogSquared.Classical.SuChart
public import GITheory.Group.Height.Outer.PSU.Levi.Chart

@[expose] public section

/-!
# Determinant and fixed vectors on the middle unitary block
-/

namespace GI.LogSquared.Classical.Twist.Data.Unitary
open CFSG.Open GI.Height.OuterBudget.Unitary Multiplicative
open scoped MatrixGroups
noncomputable section

variable {F : Type} [Field F] [StarRing F] {n q : ℕ}

omit [StarRing F] in
theorem block_det (u : Col n F ≃ₗ[F] Col n F) :
    LinearEquiv.det (block u) = LinearEquiv.det u := by
  apply Units.ext
  rw [LinearEquiv.coe_det,LinearEquiv.coe_det]
  change LinearMap.det ((LinearMap.id : F →ₗ[F] F).prodMap
    (u.toLinearMap.prodMap (LinearMap.id : F →ₗ[F] F))) = _
  rw [LinearMap.det_prodMap,LinearMap.det_prodMap,LinearMap.det_id,one_mul,mul_one]

variable (d : Model F q)

def smaller : StatedSU n q F →* SU (Fin n) F where
  toFun g := ⟨block (act g),(mem_SU _).mpr ⟨block_form _ (invariant d g),
    by rw [block_det,det_act d]⟩⟩
  map_one' := by
    apply Subtype.ext
    refine LinearEquiv.ext fun x => ?_
    exact Prod.ext rfl (Prod.ext (act_one _) rfl)
  map_mul' g h := by
    apply Subtype.ext
    refine LinearEquiv.ext fun x => ?_
    exact Prod.ext rfl (Prod.ext (act_mul g h _) rfl)

variable {g : SU (Fin n) F}
    (he : g.val (0,0,1) = (0,0,1)) (hf : g.val (1,0,0) = (1,0,0))

include he hf

theorem fixes_block (v : V (Fin n) F) :
    g.val v = (v.1,Levi.middle g v.2.1,v.2.2) := by
  have h := preserve g (1,0,0) v
  rw [hf] at h
  have hp : g ∈ Levi.parabolic (Fin n) F := ⟨1,one_ne_zero,by rw [one_smul]; exact he⟩
  refine Prod.ext (Recognize.first_component he v) (Prod.ext ?_ ?_)
  · rw [Levi.second hp,show g.val (Levi.f (Fin n) F) = (1,0,0) from hf]
    simp
  simpa [form] using h

theorem stabilizer [Finite F] : ∃ l : StatedSU n q F, smaller d l = g := by
  have hin : Function.Injective (Levi.middle g) := by
    intro x y h
    have heq : g.val (0,x,0) = g.val (0,y,0) := by
      rw [fixes_block he hf,fixes_block he hf]
      exact Prod.ext rfl (Prod.ext h rfl)
    exact congrArg (fun z => z.2.1) (g.val.injective heq)
  let u := LinearEquiv.ofBijective (Levi.middle g) ⟨hin,Finite.surjective_of_injective hin⟩
  have eq : block u = g.val := LinearEquiv.ext fun x => (fixes_block he hf x).symm
  have det : LinearEquiv.det u = 1 := by rw [← block_det,eq,determinant]
  have hp : g ∈ Levi.parabolic (Fin n) F := ⟨1,one_ne_zero,by rw [one_smul]; exact he⟩
  have hu : ∀ x y, B (u x) (u y) = B x y := Levi.B_middle hp
  refine ⟨realize d u det hu,Subtype.ext ?_⟩
  change block (act (realize d u det hu)) = _
  rw [act_realize,eq]

omit he hf in
theorem block_iff [Finite F] :
    (∃ l : StatedSU n q F, smaller d l = g) ↔
      g.val (0,0,1) = (0,0,1) ∧ g.val (1,0,0) = (1,0,0) := by
  constructor
  · rintro ⟨l,rfl⟩
    exact ⟨Prod.ext rfl (Prod.ext (map_zero (act l)) rfl),
      Prod.ext rfl (Prod.ext (map_zero (act l)) rfl)⟩
  rintro ⟨h,k⟩
  exact stabilizer d h k

end
end GI.LogSquared.Classical.Twist.Data.Unitary
