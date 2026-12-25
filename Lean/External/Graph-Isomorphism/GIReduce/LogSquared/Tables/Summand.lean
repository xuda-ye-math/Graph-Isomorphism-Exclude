module

public import GIReduce.LogSquared.Tables.Parabolic

@[expose] public section

/-!
# The complementary block

Fixing the first a rows and columns of the identity matrix leaves
exactly the special linear group on the other b coordinates.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star.Linear
open Matrix GI.Tables
open scoped MatrixGroups

variable {F : Type} [Field F] {a b n r B : ℕ}

def pad (a : ℕ) : SL(b,F) →* Special F a b :=
  MonoidHom.mk' (fun g => ⟨fromBlocks 1 0 0 g.val, by
    rw [det_fromBlocks_zero₂₁,det_one,one_mul,g.property]⟩) (by
      intro g h
      apply Subtype.ext
      change fromBlocks 1 0 0 (g*h).val =
        fromBlocks (1 : Matrix (Fin a) (Fin a) F) 0 0 g.val * fromBlocks 1 0 0 h.val
      simp [fromBlocks_multiply])

theorem pad_val (x : SL(b,F)) :
    (pad a x).val = fromBlocks (1 : Matrix (Fin a) (Fin a) F) 0 0 x.val := rfl

theorem pad_ker : Function.Injective (pad (F := F) (b := b) a) := by
  intro g h he
  have hm : fromBlocks (1 : Matrix (Fin a) (Fin a) F) 0 0 g.val =
      fromBlocks 1 0 0 h.val := congrArg Subtype.val he
  exact Subtype.ext (fromBlocks_inj.mp hm).2.2.2

theorem pad_inside : (pad (F := F) (b := b) a).range ≤ parabolic F a b := by
  rintro _ ⟨g,rfl⟩
  exact ⟨fun _ _ => rfl,by rw [← map_inv]; exact fun _ _ => rfl⟩

def pinned (g : Special F a b) : Prop :=
  ∀ i : Fin a, ∀ j : Space a b,
    g.val (.inl i) j = (1 : Matrix (Space a b) (Space a b) F) (.inl i) j ∧
    g.val j (.inl i) = (1 : Matrix (Space a b) (Space a b) F) j (.inl i)

theorem pad_iff (g : Special F a b) : g ∈ (pad a).range ↔ pinned g := by
  constructor
  · rintro ⟨x,rfl⟩ i (j|j) <;>
      simp [pad_val,Matrix.one_apply]
  intro h
  let D : Matrix (Fin b) (Fin b) F := g.val.submatrix Sum.inr Sum.inr
  have he : g.val = fromBlocks 1 0 0 D := by
    ext (i|i) (j|j)
    · rw [(h i _).1]
      simp [Matrix.one_apply]
    · rw [(h i _).1]
      simp
    · rw [(h j _).2]
      simp
    rfl
  have hd : D.det = 1 := by
    have hd : g.val.det = 1 := g.property
    rwa [he,det_fromBlocks_zero₂₁,det_one,one_mul] at hd
  exact ⟨⟨D,hd⟩,Subtype.ext he.symm⟩

end GI.LogSquared.Star.Linear
