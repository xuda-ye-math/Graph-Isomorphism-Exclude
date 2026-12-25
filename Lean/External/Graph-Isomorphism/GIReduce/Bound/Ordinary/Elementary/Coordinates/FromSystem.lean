module

public import GIReduce.Bound.Ordinary.Elementary.Coordinates.JoinedScheme
public import GIReduce.Bound.Ordinary.TopPrincipal.Decompose.Decomposition

@[expose] public section

/-!
# The combined scheme from a complete algebra decomposition

Restrict the motion to moving slots and to each fixed slot. Their
combination recovers the same operator on the entire indexed tensor.
Thus generation of the complete endomorphism algebra suffices here,
without an additional choice of tensor intertwiners.
-/

noncomputable section

namespace GI.Vector.Coordinates.Join

open GI.FiniteAlgebra Module
open scoped TensorProduct

variable {F G U X J : Type} [Field F] [Group G] [AddCommGroup U] [Module F U]
    {V : X ⊕ J → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    {ρ : LinearRight F G U} {π : G →* Equiv.Perm X}

abbrev extend (π : G →* Equiv.Perm X) (J : Type) : G →* Equiv.Perm (X ⊕ J) :=
  (Equiv.Perm.sumCongrHom X J).comp (π.prod 1)

variable (S : Decompose.System ρ (extend π J) V)

def expand (V : X ⊕ J → Type) [∀ i, AddCommGroup (V i)] (v : ∀ i, V (.inl i)) :
    ∀ k, V k
  | .inl i => v i
  | .inr _ => 0

def moving : TensorMotion F (fun i => V (.inl i)) G where
  π := π
  lift g i := S.motion.lift g (.inl i)
  one i v := S.motion.one (.inl i) (expand V v)
  mul g h i := by
    obtain ⟨c,hc⟩ := S.motion.mul g h (.inl i)
    exact ⟨c,fun v => hc (expand V v)⟩

def line (j : J) : Normalized F G (V (.inr j)) where
  act g := S.motion.lift g (.inr j)
  one v := by
    classical
    have h := S.motion.one (.inr j) (Function.update (fun _ => 0) (.inr j) v)
    change S.motion.lift 1 (.inr j)
      (Function.update (fun k => (0 : V k)) (.inr j) v (.inr j)) = _ at h
    simpa only [Function.update_self] using! h
  act_mul g h := by
    classical
    obtain ⟨c,hc⟩ := S.motion.mul g h (.inr j)
    refine ⟨c,fun v => ?_⟩
    let w := Function.update (fun k => (0 : V k)) (.inr j) v
    have e : w (.inr j) = v := Function.update_self ..
    have he : S.motion.lift (g*h) (.inr j) (w (.inr j)) =
        (c : F) • S.motion.lift h (.inr j) (S.motion.lift g (.inr j) (w (.inr j))) :=
      hc w
    rw [e] at he
    exact he

theorem lift_eq (g : G) :
    (motion V (moving S) (line S)).lift g = S.motion.lift g := by
  funext k
  cases k <;> rfl

theorem operator_eq (g : G) :
    (motion V (moving S) (line S)).operator g = S.motion.operator g := by
  unfold TensorMotion.operator
  rw [lift_eq]
  rfl

variable [Fintype X] [Fintype J] [DecidableEq X] [DecidableEq J]
    [Module.Finite F U] [Nontrivial U] [∀ i, Module.Finite F (V i)]

def realization : Realization V (moving S) (line S) ρ where
  e := S.realization.choose
  acts g := by
    rw [operator_eq]
    exact S.realization.choose_spec.2 g

end GI.Vector.Coordinates.Join
