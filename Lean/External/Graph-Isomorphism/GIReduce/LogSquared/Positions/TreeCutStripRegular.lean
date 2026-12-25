module

public import GIReduce.LogSquared.Positions.TreeCutStripGuard

@[expose] public section

/-!
# The zero-leading fibre forces the composition law on trailing columns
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
variable (ho : OrbitLaws A u)

variable (hz : ∀ g, u g = 0)

include hz in
theorem zero_front_hit (b t : W →ₗ[F] V) (g : G) :
    rowHit A u (0,b) (0,t) g ↔ runStrip A b g = t := by
  constructor
  · rintro ⟨a,d,h⟩
    have he : runStrip A b g + (leading A (0 : R →ₗ[F] V) g + u g).comp d = t :=
      congrArg Prod.snd h
    simpa only [leading,LinearMap.comp_zero,hz,add_zero,LinearMap.zero_comp] using he
  intro h
  refine ⟨1,0,?_⟩
  rw [pure_one]
  simp only [rowMove,leading,LinearMap.comp_zero,hz,add_zero,h]

include ho hz in
theorem regular_law : Coherent A where
  one b := (zero_front_hit A u hz b b 1).mp (ho.one _)
  mul b g h := (zero_front_hit A u hz b _ _).mp (ho.mul
    ((zero_front_hit A u hz _ _ g).mpr rfl) ((zero_front_hit A u hz _ _ h).mpr rfl))

def blockLabels (m n : Arrays F R W V) := {g | rowHit A u m n g}

include hz in
theorem regular_labels (m n : Arrays F R W V) :
    blockLabels A u m n = stripLabels A m.1 n.1 m.2 n.2 := by
  ext g
  simp only [blockLabels,rowHit,pureMove,rowMove,hz,add_zero,stripLabels,
    Set.mem_ofPred_eq,Prod.ext_iff]

end Cut

end Mixed
end GI.LogSquared.Positions
end

