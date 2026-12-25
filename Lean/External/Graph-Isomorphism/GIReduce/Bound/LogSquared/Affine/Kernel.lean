module

public import GIReduce.Bound.LogSquared.Affine.Displacement
public import GITheory.Group.Maps.Actions

@[expose] public section

/-!
# The row kernel is invisible to linear transport

A kernel element centralizes every marker modulo the denominator.
If the normal kernel acted nontrivially on the simple module, the
two commuting restrictions would make the cocycle principal.
-/

set_option autoImplicit false
namespace GI.LogSquared.Affine
open GI.Vector.Affine GI.FiniteAlgebra Subgroup
variable {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {x : Job N} {w : x.Seed}

namespace Rows
variable (R : Rows w m)

theorem centralizes (g : N.G) (hg : g ∈ R.action.toPerm.ker) :
    w.q g ∈ centralizer (w.S : Set _) := by
  rw [← R.generates, centralizer_closure]
  apply mem_centralizer_iff.mpr
  rintro _ ⟨i,rfl⟩
  have h := R.move i g
  rw [(R.action.ker_iff_fixed g).mp hg i,map_mul,map_mul,map_inv] at h
  have he := congrArg (w.q g * ·) h
  rw [← mul_assoc (w.q g),mul_inv_cancel_left] at he
  exact he.symm

theorem invisible (hs : N.action.Simple) (hn : ¬ Principal N.action x.f) :
    Kills N.action R.action.toPerm.ker := by
  by_contra hk
  apply noncommuting x.cocycle hn (noFixed hs w.active)
    (semisimple_normal hs R.action.toPerm.ker) (noFixed hs hk)
  apply w.silent.commutes x.cocycle
  intro t ht g hg
  exact mem_centralizer_iff.mp (R.centralizes g hg) _ (mem_map_of_mem w.q ht)

theorem same (hs : N.action.Simple) (hn : ¬ Principal N.action x.f)
    {g h : N.G} (he : R.action.toPerm g = R.action.toPerm h) (v : N.V) :
    N.action.act g v = N.action.act h v := by
  have hker : g*h⁻¹ ∈ R.action.toPerm.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,he,mul_inv_cancel]
  simpa only [← N.action.act_mul,inv_mul_cancel_right] using
    congrArg (N.action.act h) (R.invisible hs hn _ hker v)

end Rows
end GI.LogSquared.Affine
