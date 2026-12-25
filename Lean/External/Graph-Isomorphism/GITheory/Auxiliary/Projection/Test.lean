module

public import GITheory.Auxiliary.Projection.Stop

@[expose] public section

/-!
# Projection tests in the original coordinates

The current target lies in both source spaces. Every exact factorization
of that target must come from two operators admitted by the old spaces.
Consequently the two new tests are necessary and may be run independently.
-/

noncomputable section

namespace GI.Auxiliary.Projection

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

variable {x y z : V} {p q : (RowEnd F V)ˣ} {a b : RowEnd F V}
  {U W : Submodule F V}
  {P Q : Set (RowEnd F V)}

theorem push_injective (p : (RowEnd F V)ˣ) : Function.Injective (fun x : V => push x p) :=
  Function.LeftInverse.injective (g := fun y => push y p⁻¹) (push_inv p)

theorem move_space {D : Subalgebra F (RowEnd F V)}
    (h : Cross P D) (hp : p.val ∈ P) :
    push y p ∈ space D (push x p) ↔ y ∈ space D x := by
  constructor
  · intro hy
    obtain ⟨a,ha,he⟩ := mem.mp hy
    exact mem.mpr ⟨a,ha,push_injective p ((h.push_commutes hp ha _).trans he)⟩
  · intro hy
    obtain ⟨a,ha,rfl⟩ := mem.mp hy
    exact mem.mpr ⟨a,ha,(h.push_commutes hp ha _).symm⟩

namespace Stage

variable (S : Stage P Q x)

def Pass (y : V) (p : (RowEnd F V)ˣ) := space S.E (push x p) = space S.E y

structure Live (y : V) : Prop where
  inU : y ∈ S.U
  inW : y ∈ S.W
  retain : ∀ p q : (RowEnd F V)ˣ, p.val ∈ P → q.val ∈ Q → push (push x p) q = y →
    push x p ∈ S.U ∧ push x q ∈ S.W

theorem start_live (h : Cross P Q) (x y : V) : (initial h x).Live y :=
  ⟨Submodule.mem_top,Submodule.mem_top,fun _ _ _ _ _ => ⟨Submodule.mem_top,Submodule.mem_top⟩⟩

variable {S}

theorem Live.flip (e : S.Live y) : S.flip.Live y :=
  ⟨e.inW,e.inU,fun a b ha hb eq =>
    (e.retain b a hb ha ((swap (S.cross _ hb _ ha) x).trans eq)).symm⟩

theorem Pass.member (h : S.Pass y p) : push x p ∈ space S.E y := h ▸ gen S.E (push x p)

theorem Pass.previous (h : S.Pass y p) (e : S.Live y) (hp : p.val ∈ P) :
    p.val ∈ S.D := by
  exact S.left.admit_point hp (space_subset e.inU S.onU h.member)

theorem Pass.cancel (h : S.Pass y p) (hp : p.val ∈ P) (h' : push z p ∈ space S.E y) :
    z ∈ S.newU := by
  apply (move_space (S.cross.right _) hp).mp
  rwa [show space S.E (push x p) = _ from h]

variable [Finite (RowEnd F V)]

theorem Live.first (e : S.Live y) (hp : p.val ∈ P) (hq : q.val ∈ Q)
    (eq : push (push x p) q = y) : S.Pass y p := by
  have h : q.val ∈ S.E := S.right.admit_point hq (e.retain _ _ hp hq eq).2
  unfold Pass
  rw [← eq,internal_unit h]

theorem Live.both (e : S.Live y) (hp : p.val ∈ P) (hq : q.val ∈ Q)
    (eq : push (push x p) q = y) : S.Pass y p ∧ S.flip.Pass y q :=
  ⟨e.first hp hq eq,e.flip.first hq hp ((swap (S.cross.symm _ hq _ hp) x).trans eq)⟩

end Stage

end GI.Auxiliary.Projection
