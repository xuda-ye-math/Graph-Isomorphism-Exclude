module

public import GIReduce.Bound.LogSquared.Boards.Size

@[expose] public section

/-!
# Conjugating a singleton inside one simple projection
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Boards
open GI.Abelian.Heavy.Compute.Central GI.Faithful GI.Faithful.Rows GI.Height
open GI.Tables.Fixed GI.Simple
variable {B X I H : Type} [Group B] [Fintype X] [Group H]
    [DecidableEq X] [DecidableEq B] {F : I → Board B X}

variable (D : Board B X) (a : D.Index) (h : letters (D.Atom a) < 9) (x : D.Atom a)

def symbol : D.Mark :=
  ⟨a,(D.alphabet a).lookup {x} (((D.alphabet a).small h _).mpr ⟨x,rfl⟩)⟩

omit [DecidableEq X] [DecidableEq B] in
theorem signal (v : D.W) : v ∈ D.signal (symbol D a h x) ↔ D.proj a v = x := by
  change D.proj a v ∈ (D.alphabet a).points.get
    ((D.alphabet a).lookup {x} (((D.alphabet a).small h _).mpr ⟨x,rfl⟩)) ↔ _
  rw [Alphabet.at_lookup,Finset.mem_singleton]

theorem inner (y : D.W) :
    D.marked y.val (symbol D a h x) =
      symbol D a h (MulAut.conj (D.proj a y) x) := by
  change D.shift y.val _ = _
  apply D.mark_eq
  · change D.move y.val a = a
    apply D.factors.injective
    apply Subgroup.ext
    intro z
    obtain ⟨v,rfl⟩ := (MulAut.conjNormal y.val : MulAut D.W).surjective z
    change D.proj (D.move y.val a) _ = 1 ↔ D.proj a (y*v*y⁻¹) = 1
    rw [D.move_kernel,map_mul,map_mul,map_inv,mul_inv_eq_one,mul_eq_left]
  ext z
  obtain ⟨v,rfl⟩ := (MulAut.conjNormal y.val : MulAut D.W).surjective z
  rw [D.signal_shift,signal,signal]
  change D.proj a v = x ↔ D.proj a (y*v*y⁻¹) = _
  rw [map_mul,map_mul,map_inv,MulAut.conj_apply,mul_left_inj,mul_right_inj]

theorem unchanged (g : B) (p : D.Mark) (hp : D.marked g p = p) (v : D.W) :
    MulAut.conjNormal g v ∈ D.signal p ↔ v ∈ D.signal p := by
  have he : D.shift g p = p := hp
  have ht := D.signal_shift g p v
  rwa [he] at ht

end GI.LogSquared.Boards
end
