module

public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Descent
public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Tensor
public import GITheory.Vector.Source.Atoms.Retained
public import GITheory.Vector.Source.Atoms.Section

@[expose] public section

/-!
# The projective action of a compressed slot

Even permutations off each selected subset act by scalars on its local
quotient. The kernel of the retained union and sign data therefore acts
by a scalar on the whole fourth power. Restriction to the independent
alternating groups uses the explicit retained equivalence.
-/

noncomputable section

namespace GI.Vector.Coordinates

open GI.FiniteAlgebra PiTensorProduct
open scoped TensorProduct

namespace Normalized

variable {F H X : Type} [Field F] [Group H] {V : X → Type}
    [∀ x, AddCommGroup (V x)] [∀ x, Module F (V x)]
    (R : ∀ x, Normalized F H (V x))

def diagonal : TensorMotion F V H where
  π := 1
  lift g x := (R x).act g
  one x v := (R x).one (v x)
  mul g h x := by
    obtain ⟨c,hc⟩ := (R x).act_mul g h
    exact ⟨c,fun v => hc (v x)⟩

variable [Fintype X]

def product : Normalized F H (⨂[F] x, V x) where
  toProjectiveRight := (diagonal R).projective
  one := (diagonal R).operator_one

theorem product_pure (g : H) (v : ∀ x, V x) :
    (product R).act g (tprod F v) = tprod F (fun x => (R x).act g (v x)) :=
  (diagonal R).pure g v

theorem product_scalar (g : H)
    (h : ∀ x, ∃ c : Fˣ, ∀ v, (R x).act g v = (c : F) • v) :
    ∃ c : Fˣ, ∀ z, (product R).act g z = (c : F) • z := by
  choose c hc using h
  refine ⟨∏ x, c x,fun z => ?_⟩
  induction z using PiTensorProduct.induction_on with
  | smul_tprod a v =>
    rw [map_smul,product_pure,show (fun x => (R x).act g (v x)) =
      (fun x => (c x : F) • v x) from funext fun x => hc x _,
      MultilinearMap.map_smul_univ,Units.coe_prod,smul_comm]
    simp only [RingHom.id_apply]
  | add x y hx hy => rw [map_add,hx,hy,smul_add]

end Normalized
end GI.Vector.Coordinates

namespace GI.Vector.Source.Atoms

open GI.Vector.Coordinates PiTensorProduct
open scoped TensorProduct

variable {Ω F : Type} [DecidableEq Ω] [Fintype Ω] [Field F]
    {B : Fin 4 → Finset Ω} {J : Subgroup (Equiv.Perm Ω)}
    {V : Fin 4 → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    (R : ∀ i, Normalized F (stabilizer B J) (V i))

def ComplementScalar : Prop :=
  ∀ (i : Fin 4) (g : stabilizer B J) (a : alternatingGroup Ω),
    a.val = g.val → a ∈ GI.Alternating.onLetters (B i)ᶜ →
      ∃ c : Fˣ, ∀ x, (R i).act g x = (c : F) • x

theorem kernel_scalar (hr : ComplementScalar R) :
    Normalized.ScalarKernel (Normalized.product R).toProjectiveRight (toFormal B J) := by
  intro g hg
  obtain ⟨a,he,ha⟩ := (ker_support B J g).mp hg
  exact Normalized.product_scalar R g (fun i => hr i g a he (ha i))

variable (hr : ComplementScalar R)
    (s : formal B J → stabilizer B J) (hs : Function.RightInverse s (toFormal B J))

def slotAction : Normalized F (formal B J) (⨂[F] i, V i) :=
  Normalized.quotient (Normalized.product R).toProjectiveRight (toFormal B J) s hs
    (kernel_scalar R hr)

theorem slot_factor (g : stabilizer B J) :
    ∃ c : Fˣ, ∀ z, (slotAction R hr s hs).act (toFormal B J g) z =
      (c : F) • (Normalized.product R).act g z :=
  Normalized.quotient_factor _ _ s hs (kernel_scalar R hr) g

def retainedAction (hJ : alternatingGroup Ω ≤ J) : Normalized F (Product B) (⨂[F] i, V i) :=
  (slotAction R hr s hs).comap
    ((retained B J).subtype.comp (retainedEquiv B J hJ).symm.toMonoidHom)

theorem retained_factor (hJ : alternatingGroup Ω ≤ J) (g : stabilizer B J)
    (hg : toFormal B J g ∈ retained B J) :
    ∃ c : Fˣ, ∀ z, (retainedAction R hr s hs hJ).act (retainedEquiv B J hJ ⟨_,hg⟩) z =
      (c : F) • (Normalized.product R).act g z := by
  change ∃ c : Fˣ, ∀ z, (slotAction R hr s hs).act
    ((retainedEquiv B J hJ).symm (retainedEquiv B J hJ ⟨_,hg⟩)).val z = _
  rw [MulEquiv.symm_apply_apply]
  exact slot_factor R hr s hs g

end GI.Vector.Source.Atoms
