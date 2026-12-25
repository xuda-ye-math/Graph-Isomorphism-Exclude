module

public import GITheory.Auxiliary.SingleExponential.Central.Layer
public import GITheory.Auxiliary.SingleExponential.Central.Exchange
public import GITheory.Auxiliary.SingleExponential.Central.Motion

@[expose] public section

/-!
# Tensor positions in a split alternating layer

The embedding of a simple factor and the associated tensor coordinate
use the same index. Conjugating by the complement acts on the former by
the local transition and on the latter by its block permutation.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central.Layer

open GI.Simple

variable {A : Type} [Group A] (L : Layer A)

scoped instance indexType : Fintype L.I := Fintype.ofFinite _
scoped instance indexDec : DecidableEq L.I := Classical.typeDecidableEq _

abbrev Basis := L.I → Index (Fin L.n)

def slot (i : L.I) : L.T →* L.N :=
  L.e.symm.toMonoidHom.comp (MonoidHom.mulSingle (fun _ : L.I => L.T) i)

def embed (i : L.I) : L.T →* A := L.N.subtype.comp (L.slot i)

theorem commute {i j : L.I} (hne : i ≠ j) (x y : L.T) :
    Commute (L.embed i x) (L.embed j y) :=
  (Pi.mulSingle_commute (f := fun _ => L.T) hne x y).map
    (L.N.subtype.comp L.e.symm.toMonoidHom)

def route : A →* Equiv.Perm L.I := indexPerm L.e

abbrev change (g : A) (i : L.I) := transition (conjugation L.e g) i

def positions : L.K →* Equiv.Perm L.I :=
  factorPerm.comp ((conjugation L.e).comp L.K.subtype)

abbrev mode (k : L.K) (i : L.I) := transition (conjugation L.e k.val) i

theorem move_any (g : A) (i : L.I) (x : L.T) :
    MulAut.conjNormal g (L.slot i x) = L.slot (L.route g i) (L.change g i x) := by
  apply L.e.injective
  change conjugation L.e g (Pi.mulSingle (M := fun _ => L.T) i x) =
    L.e (L.e.symm (Pi.mulSingle (M := fun _ => L.T) (L.route g i) (L.change g i x)))
  rw [MulEquiv.apply_symm_apply]
  funext j
  obtain ⟨j,rfl⟩ := (L.route g).surjective j
  have he (y : L.I → L.T) :
      conjugation L.e g y (L.route g j) = L.change g j (y j) :=
    (transition_eval _ _ _).symm
  rw [he]
  by_cases e : j = i
  · rw [e,Pi.mulSingle_eq_same,Pi.mulSingle_eq_same]
  rw [Pi.mulSingle_eq_of_ne e,Pi.mulSingle_eq_of_ne ((L.route g).injective.ne e),map_one]

theorem moves (k : L.K) (i : L.I) (x : L.T) :
    MulAut.conjNormal k.val (L.slot i x) = L.slot (L.positions k i) (L.mode k i x) :=
  L.move_any k.val i x

theorem travel (k : L.K) (i : L.I) (x : L.T) :
    MulAut.conj k.val (L.embed i x) = L.embed (L.positions k i) (L.mode k i x) :=
  congrArg Subtype.val (L.moves k i x)

def motion : L.K →* Equiv.Perm L.Basis where
  toFun k := Tensor.move (L.positions k) (fun i => turning (L.mode k i))
  map_one' := by
    simp only [mode,Subgroup.coe_one,map_one,transition_one,turning_one]
    exact Tensor.move_one
  map_mul' k t := by
    rw [map_mul,← Tensor.move_mul]
    apply congrArg (Tensor.move _)
    funext i
    rw [mode,Subgroup.coe_mul,map_mul,transition_mul,
      turning_mul (L.transition_mem k _) (L.transition_mem t i)]
    rfl

def permutation (F : Type) [Field F] : L.K →* GL L.Basis F :=
  (Tensor.permutation F).comp L.motion

end GI.Auxiliary.SingleExponential.Central.Layer
