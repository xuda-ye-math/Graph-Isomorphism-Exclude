module

public import GIReduce.Bound.Ordinary.Nonprincipal.Rows
public import GIReduce.Bound.Ordinary.Nonprincipal.Positions
public import GIReduce.Bound.Ordinary.Nonprincipal.Realize.Letters

@[expose] public section

/-!
# One local permutation domain for all orbit sums

Choose one base orbit. A row moving between two orbits yields a loop
at the base by adjoining the two chosen transports. Composition cancels
the middle transport. On a kernel tuple each loop is a conjugate of
its own entry, so the loop reads exactly that orbit's affine image.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Subgroup

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} (w : x.Seed)
    (s : List N.G) [(listGroup s).Normal]

open GI.Abelian.Types

variable (O D : w.Orbit s)

def orbitRoute (g : N.G) : w.OrbitStab s O :=
  ⟨w.orbitSend s O D * g * (w.orbitSend s O ((w.orbitLayer s).action.act D g))⁻¹,by
    change (w.orbitLayer s).action.act O _ = O
    rw [RightAction.act_mul,RightAction.act_mul,w.orbitSend_spec]
    exact ((w.orbitLayer s).action.act_eq_iff _ _ _).mp (w.orbitSend_spec s O _)⟩

theorem orbitRoute_one : w.orbitRoute s O D 1 = 1 := by
  apply Subtype.ext
  simp [orbitRoute]

theorem orbitRoute_mul (g h : N.G) :
    w.orbitRoute s O D (g*h) =
      w.orbitRoute s O D g * w.orbitRoute s O ((w.orbitLayer s).action.act D g) h := by
  apply Subtype.ext
  simp [orbitRoute,mul_assoc,RightAction.act_mul]

theorem orbitRoute_kernel (hs : N.action.Simple) (hn : ¬ Principal N.action x.f)
    (h : listGroup s) :
    w.orbitPerm s O (w.orbitRoute s O D h.val) = 1 ↔ h ∈ (w.orbitGamma s D).ker := by
  let g := w.orbitSend s O D
  have he : w.orbitRoute s O D h.val =
      w.orbit_inclusion s O (MulAut.conjNormal g h) := by
    apply Subtype.ext
    change w.orbitSend s O D * h.val *
      (w.orbitSend s O ((w.orbitLayer s).action.act D h.val))⁻¹ = (MulAut.conjNormal g h).val
    rw [w.orbit_fixed s D h.property,MulAut.conjNormal_apply]
  have ht := w.orbitGamma_move s D hs hn g⁻¹ h
  have hg : (w.orbitLayer s).action.act D g⁻¹ = O :=
    ((w.orbitLayer s).action.act_eq_iff _ _ _).mp (w.orbitSend_spec s O D)
  rw [hg,inv_inv] at ht
  rw [← MonoidHom.mem_ker,w.orbitPerm_affine s O hs hn,he]
  exact ht.symm

variable {Q : Type} [Group Q] (t : Projection (listGroup s) Q)

theorem orbitRow_label (z : (w.orbitMatrix s t).group) :
    (w.orbitLayer s).action.act D ((w.orbitMatrix s t).atRow z D) =
      (w.orbitTop s t).act D ((w.orbitMatrix s t).outer z) := by
  rw [← w.orbitTop_apply s t,(w.orbitMatrix s t).atRow_top]

abbrev OrbitBlocks := Wreath (Equiv.Perm (Fin (w.orbitWidth s O))) (w.Orbit s)

def orbitBlocks : (w.orbitMatrix s t).group →* w.OrbitBlocks s O where
  toFun z := ⟨fun i => w.orbitPerm s O (w.orbitRoute s O i ((w.orbitMatrix s t).atRow z i)),
    (w.orbitTop s t).toPerm ((w.orbitMatrix s t).outer z)⟩
  map_one' := by
    refine Wreath.ext (funext fun i => ?_) ?_
    · dsimp only
      rw [(w.orbitMatrix s t).atRow_one,w.orbitRoute_one,map_one]; rfl
    · rw [map_one,map_one]; rfl
  map_mul' z y := by
    refine Wreath.ext (funext fun i => ?_) ?_
    · rw [Wreath.mul_base]
      dsimp only
      rw [(w.orbitMatrix s t).atRow_mul,w.orbitRoute_mul,w.orbitRow_label,
        map_mul,RightAction.inv_toPerm_apply]
      rfl
    · rw [map_mul,map_mul]; rfl

theorem orbitBlocks_kernel (hs : N.action.Simple) (hn : ¬ Principal N.action x.f)
    (f : w.Orbit s → listGroup s) :
    w.orbitBlocks s O t ((w.orbitMatrix s t).separately f) = 1 ↔
      ∀ i, f i ∈ (w.orbitGamma s i).ker := by
  constructor
  · intro he i
    exact (w.orbitRoute_kernel s O i hs hn _).mp (congrFun (congrArg Wreath.base he) i)
  · intro h
    refine Wreath.ext (funext fun i => ?_) ?_
    · exact (w.orbitRoute_kernel s O i hs hn _).mpr (h i)
    · exact map_one (w.orbitTop s t).toPerm

end GI.Vector.Affine.Job.Seed
