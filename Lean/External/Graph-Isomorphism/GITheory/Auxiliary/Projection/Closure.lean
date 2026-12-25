module

public import GITheory.Auxiliary.Projection.Preserve

@[expose] public section

/-!
# Detecting preservation at a single vector

For a cyclic space over a commuting algebra, testing the image of
its generator suffices to test preservation of the entire space.
This makes the next algebra monotone on the decreasing spaces.
-/

noncomputable section

namespace GI.Auxiliary.Projection

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

def Cross (P Q : Set (RowEnd F V)) : Prop := ∀ a ∈ P, ∀ b ∈ Q, a*b = b*a

structure Detected (P : Set (RowEnd F V)) (x : V) (U : Submodule F V) : Prop where
  base : x ∈ U
  detect : ∀ a ∈ P, a.unop x ∈ U → a ∈ preserve U

variable {x y z : V} {p q : (RowEnd F V)ˣ} {a b : RowEnd F V}
  {D E : Subalgebra F (RowEnd F V)} {U W : Submodule F V}
  {P Q : Set (RowEnd F V)}

theorem row_finite (F V : Type*) [Field F] [AddCommGroup V] [Module F V] [Finite V] :
    Finite (RowEnd F V) :=
  Finite.of_injective (fun a : RowEnd F V => ⇑a.unop)
    fun _ _ h => row_ext (congrFun h)

namespace Cross

theorem symm (h : Cross P Q) : Cross Q P := fun b hb a ha => (h a ha b hb).symm

theorem mono (h : Cross P Q) {P' Q'} (hp : P' ⊆ P) (hq : Q' ⊆ Q) : Cross P' Q' :=
  fun a ha b hb => h a (hp ha) b (hq hb)

theorem right (h : Cross P Q) (W : Submodule F V) : Cross P (generated Q W) := by
  have he : generated Q W ≤ Subalgebra.centralizer F P :=
    generated_le fun b hb => (Subalgebra.mem_centralizer_iff _).mpr fun a ha => h a ha b hb
  exact fun a ha b hb => (Subalgebra.mem_centralizer_iff _).mp (he hb) a ha

theorem both (h : Cross P Q) (U W : Submodule F V) :
    Cross (F := F) (V := V) (generated P U) (generated Q W) := ((h.right W).symm.right U).symm

theorem detect (h : Cross P E) (x : V) : Detected P x (space E x) := by
  refine ⟨gen _ _,?_⟩
  intro a ha hx y hy
  obtain ⟨b,hb,rfl⟩ := mem.mp hy
  rw [← row_mul,h.symm b hb a ha,row_mul]
  exact space_preserved hx hb

theorem push_commutes (h : Cross P E) (hp : p.val ∈ P) (he : a ∈ E) (x : V) :
    push (a.unop x) p = a.unop (push x p) :=
  congrArg (fun r : RowEnd F V => r.unop x) (h.symm a he p.val hp)

end Cross

namespace Detected

theorem top (P : Set (RowEnd F V)) (x : V) : Detected P x ⊤ :=
  ⟨Submodule.mem_top,fun _ _ _ _ _ => Submodule.mem_top⟩

theorem admit_point (h : Detected P x U) (ha : a ∈ P) (hx : a.unop x ∈ U) :
    a ∈ generated P U :=
  mem_generated ha (h.detect a ha hx)

theorem nested (h : Detected P x U) (hx : x ∈ W) (hw : W ≤ U) :
    generated P W ≤ generated P U := by
  apply Algebra.adjoin_le
  intro a ha
  exact h.admit_point ha.1 (hw (acts ha.2 hx))

end Detected

end GI.Auxiliary.Projection
