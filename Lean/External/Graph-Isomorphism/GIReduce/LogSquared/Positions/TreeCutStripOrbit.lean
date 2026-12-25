module

public import GIReduce.LogSquared.Positions.TreeCutStripRigid

@[expose] public section

/-!
# Normalized array representatives and composition of their correction orbits
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport
variable {F V W R G : Type} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [AddCommGroup R] [Module F R] [Group G]
variable (A : Strip F G V W) (u : G → (R →ₗ[F] V))

abbrev Arrays (F R W V : Type) [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [AddCommGroup R] [Module F R] :=
  (R →ₗ[F] V) × (W →ₗ[F] V)

def pureMove (m : Arrays F R W V) (a : (End F R)ˣ) (d : W →ₗ[F] R) :
    Arrays F R W V := (m.1.comp a.val, m.2 + m.1.comp d)

theorem pure_one (m : Arrays F R W V) : pureMove m 1 0 = m := by
  simp [pureMove]
  rfl

theorem pure_zero (a : (End F R)ˣ) (d : W →ₗ[F] R) :
    pureMove (0 : Arrays F R W V) a d = 0 := by
  simp [pureMove]

def rowMove (m : Arrays F R W V) (g : G) : Arrays F R W V :=
  (leading A m.1 g + u g,runStrip A m.2 g)

def rowHit (m n : Arrays F R W V) (g : G) : Prop :=
  ∃ a d, pureMove (rowMove A u m g) a d = n

structure OrbitLaws (A : Strip F G V W) (u : G → (R →ₗ[F] V)) : Prop where
  one : ∀ m, rowHit A u m m 1
  mul : ∀ {m n t g h}, rowHit A u m n g → rowHit A u n t h → rowHit A u m t (g*h)

theorem row_hit (m : Arrays F R W V) (g : G) : rowHit A u m (rowMove A u m g) g :=
  ⟨1,0,pure_one _⟩

theorem row_injective (g : G) : Function.Injective (fun m => rowMove A u m g) := by
  intro m n he
  have hl : leading A m.1 g = leading A n.1 g := add_right_cancel (congrArg Prod.fst he)
  have hr : trailing A g m.2 = trailing A g n.2 := add_right_cancel (congrArg Prod.snd he)
  refine Prod.ext (LinearMap.ext fun v => (A.left.act g).injective
    (LinearMap.congr_fun hl v)) (LinearMap.ext fun w => ?_)
  obtain ⟨v,rfl⟩ := (A.right g).surjective w
  exact (A.left.act g).injective (LinearMap.congr_fun hr v)

end Cut

end Mixed
end GI.LogSquared.Positions
end

