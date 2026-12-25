module

public import GIReduce.LogSquared.Positions.TreeCutStripChange

@[expose] public section

/-!
# Normalize an arbitrary triangular correction including its two affine offsets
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
variable (a : G → (End F R)ˣ) (d : G → (W →ₗ[F] R))
    (m n : Arrays F R W V)

def rawMove (g : G) : Arrays F R W V :=
  pureMove (leading A m.1 g,trailing A g m.2) (a g) (d g) + (u g,A.offset g)

def normalizedHead (g : G) := (u g).comp ((a g)⁻¹).val

def normalizedStrip : Strip F G V W where
  left := A.left
  right := A.right
  offset g := A.offset g - (normalizedHead u a g).comp (d g)

theorem raw_normal (g : G) :
    rawMove A u a d m g =
    pureMove (rowMove (normalizedStrip A u a d) (normalizedHead u a) m g) (a g) (d g) := by
  have he : (normalizedHead u a g).comp (a g).val = u g := by
    change ((u g).comp ((a g)⁻¹).val).comp (a g).val = u g
    rw [LinearMap.comp_assoc,show ((a g)⁻¹).val.comp (a g).val = LinearMap.id from
      Units.inv_mul (a g),LinearMap.comp_id]
  apply Prod.ext
  · change (leading A m.1 g).comp (a g).val + u g =
      (leading A m.1 g + normalizedHead u a g).comp (a g).val
    rw [LinearMap.add_comp,he]
  · change trailing A g m.2 + (leading A m.1 g).comp (d g) + A.offset g =
      trailing A g m.2 + (A.offset g - (normalizedHead u a g).comp (d g)) +
      (leading A m.1 g + normalizedHead u a g).comp (d g)
    rw [LinearMap.add_comp]
    abel

def rawLabels := {g | n ∈ pureOrbit (rawMove A u a d m g)}

theorem raw_labels :
    rawLabels A u a d m n =
    blockLabels (normalizedStrip A u a d) (normalizedHead u a) m n := by
  ext g
  change n ∈ pureOrbit (rawMove A u a d m g) ↔ _
  rw [raw_normal,pure_orbit_eq]
  rfl

structure RawLaws (A : Strip F G V W) (u : G → (R →ₗ[F] V))
    (a : G → (End F R)ˣ) (d : G → (W →ₗ[F] R)) : Prop where
  one : ∀ b, 1 ∈ rawLabels A u a d b b
  mul : ∀ {b c t g h}, g ∈ rawLabels A u a d b c →
    h ∈ rawLabels A u a d c t → g*h ∈ rawLabels A u a d b t

theorem normalized_laws (hl : RawLaws A u a d) :
    OrbitLaws (normalizedStrip A u a d) (normalizedHead u a) where
  one b := by
    have he := hl.one b
    rw [raw_labels] at he
    exact he
  mul := by
    intro b c t g h hb hc
    change g*h ∈ blockLabels _ _ b t
    rw [← raw_labels]
    exact hl.mul (c := c) (by rw [raw_labels]; exact hb) (by rw [raw_labels]; exact hc)

end Cut

end Mixed
end GI.LogSquared.Positions
end

