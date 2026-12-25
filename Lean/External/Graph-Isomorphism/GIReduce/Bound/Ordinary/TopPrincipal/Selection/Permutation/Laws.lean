module

public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Permutation.Stabilizer

@[expose] public section

/-!
# Composition of the quotient transports

Specifying the target slot by an equality makes the product law
an ordinary equality of isomorphisms. The heterogeneous versions
recover the laws with the natural dependent target indices.
-/

noncomputable section
namespace GI.Vector.Affine.Frame.Selection

variable {p d a R : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode}
    {B : N.Packing K a R} (z : Selection B)

theorem at_target (g : N.G) (i j : z.family.I) (e : z.π g i = j) :
    z.family.U j = (z.family.U i).map (MulAut.conj g).toMonoidHom := by
  rw [← e,z.U_π]

def slotEquivAt (g : N.G) (i j : z.family.I) (e : z.π g i = j) :
    z.family.U i ≃* z.family.U j :=
  (z.family.slot i).carrierEquiv _ g (z.at_target g i j e)

theorem slotEquivAt_val (g : N.G) (i j : z.family.I) (e : z.π g i = j)
    (u : z.family.U i) : (z.slotEquivAt g i j e u).val = g * u.val * g⁻¹ := rfl

def factorEquivAt (g : N.G) (i j : z.family.I) (e : z.π g i = j) :
    z.family.T i ≃* z.family.T j :=
  (z.family.slot i).quotientEquiv _ g (z.at_target g i j e)

theorem factorEquivAt_apply (g : N.G) (i j : z.family.I) (e : z.π g i = j)
    (u : z.family.U i) :
    z.factorEquivAt g i j e ((z.family.slot i).π u) =
      (z.family.slot j).π (z.slotEquivAt g i j e u) :=
  (z.family.slot i).quotientEquiv_apply _ g (z.at_target g i j e) u

theorem factorEquivAt_one (i : z.family.I) (e : z.π 1 i = i) :
    z.factorEquivAt 1 i i e = MulEquiv.refl (z.family.T i) := by
  apply MulEquiv.ext
  intro t
  obtain ⟨u,rfl⟩ := (z.family.slot i).onto t
  rw [factorEquivAt_apply,MulEquiv.refl_apply]
  apply congrArg (z.family.slot i).π
  apply Subtype.ext
  rw [slotEquivAt_val,inv_one,mul_one,one_mul]

theorem factorEquivAt_mul (g h : N.G) (i j k : z.family.I)
    (eh : z.π h i = j) (eg : z.π g j = k) (e : z.π (g*h) i = k) :
    z.factorEquivAt (g*h) i k e =
      (z.factorEquivAt h i j eh).trans (z.factorEquivAt g j k eg) := by
  apply MulEquiv.ext
  intro t
  obtain ⟨u,rfl⟩ := (z.family.slot i).onto t
  rw [MulEquiv.trans_apply,factorEquivAt_apply,factorEquivAt_apply,factorEquivAt_apply]
  apply congrArg (z.family.slot k).π
  apply Subtype.ext
  simp only [slotEquivAt_val,mul_inv_rev,mul_assoc]

theorem factorEquivAt_stabilizer (i : z.family.I) (g : z.slotStabilizer i) :
    z.factorEquivAt g.val i i (z.slot_fixed i g) = z.localAut i g := rfl

theorem factorEquiv_heq (g : N.G) (i j : z.family.I) (e : z.π g i = j) :
    HEq (z.factorEquiv g i) (z.factorEquivAt g i j e) := by
  subst j
  rfl

theorem factorEquiv_one (i : z.family.I) :
    HEq (z.factorEquiv 1 i) (MulEquiv.refl (z.family.T i)) := by
  have he : z.π 1 i = i := by rw [map_one,Equiv.Perm.one_apply]
  exact (z.factorEquiv_heq 1 i i he).trans (heq_of_eq (z.factorEquivAt_one i he))

theorem factorEquiv_mul (g h : N.G) (i : z.family.I) :
    HEq (z.factorEquiv (g*h) i)
      ((z.factorEquiv h i).trans (z.factorEquiv g (z.π h i))) := by
  have he : z.π (g*h) i = z.π g (z.π h i) := by rw [map_mul,Equiv.Perm.mul_apply]
  exact (z.factorEquiv_heq (g*h) i _ he).trans
    (heq_of_eq (z.factorEquivAt_mul g h i _ _ rfl rfl he))

end GI.Vector.Affine.Frame.Selection
