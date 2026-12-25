module

public import GIReduce.Bound.LogSquared.Active.Blocks

@[expose] public section

/-!
# A polynomial degree replacement for the affine orbit chart
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Affine.Marker
open GI.Vector.Affine GI.FiniteAlgebra Subgroup GI.Sift
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} {w : x.Seed}
    (s : List N.G) [(listGroup s).Normal] (O : w.Orbit s)
    (z : Marker w (w.orbitRep s O))
open GI.Abelian.Types
variable {Q : Type} [Group Q] (t : Projection (listGroup s) Q)

variable {m : ℕ} (σ : Q →* Equiv.Perm (Fin m))

def degree (m : ℕ) :=
  m + ((w.orbitLayer s).count + (w.orbitLayer s).count * width s O z)

def encode : Blocks s O z →*
    Equiv.Perm (Fin ((w.orbitLayer s).count + (w.orbitLayer s).count * width s O z)) :=
  Wreath.numbered _ (MonoidHom.id _)

theorem encode_injective : Function.Injective (encode s O z) :=
  Wreath.numbered_injective _ _ Function.injective_id

def packing : Q × Blocks s O z →* Equiv.Perm (Fin (degree s O z m)) :=
  finSumFinEquiv.permCongrHom.toMonoidHom.comp
    ((Equiv.Perm.sumCongrHom _ _).comp (σ.prodMap (encode s O z)))

theorem packing_injective (hσ : Function.Injective σ) : Function.Injective (packing s O z σ) := by
  intro a b he
  have h := Equiv.Perm.sumCongrHom_injective (finSumFinEquiv.permCongrHom.injective he)
  exact Prod.ext (hσ (congrArg Prod.fst h)) (encode_injective s O z (congrArg Prod.snd h))

def chart : (w.orbitMatrix s t).group →* Equiv.Perm (Fin (degree s O z m)) :=
  (packing s O z σ).comp ((w.orbitMatrix s t).outer.prod (blocks s O z t))

theorem chart_kernel (hσ : Function.Injective σ) :
    (chart s O z t σ).ker = (w.orbitChart s O t σ).ker := by
  ext g
  rw [w.orbitChart_iff s O t σ hσ,chart,MonoidHom.ker_comp_of_injective _ _
    (packing_injective s O z σ hσ),MonoidHom.mem_ker,← blocks_iff s O z t]
  exact Prod.mk.injEq _ _ _ _ |>.to_iff

theorem degree_le (hs : N.action.Simple) (hn : ¬ Principal N.action x.f) :
    degree s O z m ≤ m + (N.dimension + N.dimension * d^ShortClass.degreePower) := by
  rw [degree,width,← mul_assoc,w.orbit_position_count]
  exact Nat.add_le_add_left (Nat.add_le_add (w.orbit_count s hs hn)
    (Nat.mul_le_mul (w.row_bound hs hn) z.size_le)) _

end GI.LogSquared.Affine.Marker
end
