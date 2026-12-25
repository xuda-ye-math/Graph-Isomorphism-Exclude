module

public import GIReduce.Bound.LogSquared.Central.Degree
public import GIReduce.Bound.LogSquared.Listed.Threshold

@[expose] public section

/-!
# Running the short intersection engine on the actual binary domain

Compression changes neither the shift nor the colouring. The submitted
degree is the size of the square action, including the empty action.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Central
open GI.Faithful GI.Faithful.Window GI.Vector.Affine
open GI.Position GI.Position.Equalizer GI.FiniteAlgebra.Transport

def clip (q : Task) : Task :=
  { q with gens := compressWith (Relative.member (MonoidHom.id (Perm q.n))) q.gens }

theorem clip_length (q : Task) : (clip q).gens.length ≤ (clip q).n^2 := by
  have h := compressWith_length (MonoidHom.id (Perm q.n)) Function.injective_id
    (Relative.correct (MonoidHom.id (Perm q.n)) Function.injective_id) q.gens
  rw [Nat.card_fin,← sq] at h
  exact h

theorem clip_valid (q : Task) (z : q.Reply) (h : (clip q).Valid z) : q.Valid z := by
  refine ⟨fun g => ?_,h.2⟩
  rw [← listGroup_compressWith (Relative.correct (MonoidHom.id (Perm q.n))
    Function.injective_id) q.gens]
  exact h.1 g

variable (B : Cyclic.Block)

def engine : Short.Engine where
  algorithm := ⟨fun q => (B.solve q.n (clip q) (Nat.le_self_pow (by decide : 2 ≠ 0) q.n)
    (clip_length q),scale q.n ^ B.fee)⟩
  correct := fun q => clip_valid q _ (B.valid _ _ _ _)

end GI.LogSquared.Central
