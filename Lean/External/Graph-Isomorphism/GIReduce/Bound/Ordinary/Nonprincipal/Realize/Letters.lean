module

public import GIReduce.Bound.Ordinary.Nonprincipal.Realize.Exposed
public import GIReduce.Bound.Ordinary.Nonprincipal.Realize.Class
public import GIReduce.Bound.Ordinary.Nonprincipal.Kernels
public import GIReduce.Bound.Height.Rows.Size
public import GITheory.Abelian.Realize.Blocks

@[expose] public section

/-!
# The permutation image on the disjoint simple domains

Identify each factor with the orbit representative by its seed
transporter. Use the common detected alphabet on all positions.
The numbered degree counts just these letters. Its kernel agrees
with all three descriptions of the local image.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra GI.Faithful.Rows GI.Simple

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} (w : x.Seed)
    (s : List N.G) [(listGroup s).Normal] (O : w.Orbit s)

local instance image_decidable (i : w.Index) : DecidableEq (w.image i) := w.imageEq i

def orbitAlphabet : Alphabet (w.Reference s O) :=
  Alphabet.compute _ (w.imageGenerators_eq (w.orbitRep s O)) (w.imageDomain _)

def orbitSize := (w.orbitAlphabet s O).points.length

theorem orbitSize_pos : 0 < w.orbitSize s O := (w.orbitAlphabet s O).positive

theorem orbitSize_bound {a : ℕ} (h : ExceptionalOrder.{0} d a) :
    w.orbitSize s O ≤ (Scales.mk d).P ^ sparseExponent a 0 :=
  (w.orbitAlphabet s O).size h (w.embeds_image _)

def orbitWidth := w.positionCount s O * w.orbitSize s O

theorem orbitWidth_pos : 0 < w.orbitWidth s O :=
  Nat.mul_pos (w.positionCount_pos s O) (w.orbitSize_pos s O)

theorem orbitWidth_bound {a : ℕ} (h : ExceptionalOrder.{0} d a) :
    w.orbitWidth s O ≤ Nat.card (w.OrbitPosition s O) * (Scales.mk d).P ^ sparseExponent a 0 := by
  rw [orbitWidth,w.positionCount_eq]
  exact Nat.mul_le_mul_left _ (w.orbitSize_bound s O h)

def orbitEncode : Wreath (MulAut (w.Reference s O)) (w.OrbitPosition s O) →*
    Equiv.Perm (Fin (w.orbitWidth s O)) :=
  Wreath.disjoint (w.positionRank s O) (w.orbitAlphabet s O).perm

theorem orbitEncode_injective : Function.Injective (w.orbitEncode s O) :=
  Wreath.disjoint_injective _ _ (w.orbitSize_pos s O) (w.orbitAlphabet s O).faithful

def orbitPerm := (w.orbitEncode s O).comp (w.orbitAut s O)

theorem orbitPerm_kernel : (w.orbitPerm s O).ker = (w.orbitAut s O).ker :=
  MonoidHom.ker_comp_of_injective _ _ (w.orbitEncode_injective s O)

theorem orbitPerm_conjugation : (w.orbitPerm s O).ker = (w.orbitConjugation s O).ker :=
  (w.orbitPerm_kernel s O).trans (w.orbitAut_kernel s O)

theorem orbitPerm_affine (hs : N.action.Simple) (hn : ¬ Principal N.action x.f) :
    (w.orbitPerm s O).ker = (w.orbitAffine s O).toPerm.ker :=
  (w.orbitPerm_conjugation s O).trans (w.orbit_affine_kernel s O hs hn).symm

theorem orbitPerm_linear (hs : N.action.Simple) (hn : ¬ Principal N.action x.f) :
    (w.orbitPerm s O).ker = ((w.orbitSystem s).localLinear O).left.ker :=
  (w.orbitPerm_conjugation s O).trans (w.orbit_linear_kernel s O hs hn).symm

abbrev OrbitPermImage := (w.orbitPerm s O).range

theorem orbitPermImage_class : GammaHat d (w.OrbitPermImage s O) :=
  N.bounded.section_of (w.orbit_section s O _ (w.orbitPerm_kernel s O).ge)

def orbitDisplay : Display (w.OrbitStab s O)
    (Wreath.rowPerm (w.positionRank s O) (w.orbitAut s O)).ker :=
  Wreath.display (w.positionRank s O) (w.orbitAlphabet s O).perm
    (w.orbitAut s O) (w.orbitSize_pos s O)

theorem orbitDisplay_points : (w.orbitDisplay s O).points.toPerm = w.orbitPerm s O :=
  RightAction.toPerm_ofPerm _

theorem orbitDisplay_fiber (i : Fin (w.positionCount s O)) :
    Nat.card ((w.orbitDisplay s O).Fiber i) = w.orbitSize s O :=
  Wreath.display_fiber _ _ _ _ i

end GI.Vector.Affine.Job.Seed
