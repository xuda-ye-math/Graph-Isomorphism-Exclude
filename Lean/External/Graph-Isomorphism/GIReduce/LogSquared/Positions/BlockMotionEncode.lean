module

public import GIReduce.LogSquared.Positions.BlockMotionRank
public import GIReduce.LogSquared.Positions.BlockCoordinates

@[expose] public section

/-!
# Faithful single-block encoding into submodules of the common ambient module
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Motion

namespace ArrayChart
variable {p : ℕ} [Fact p.Prime] {A G : Type} [Ring A] [Group G]
    {N : Subgroup G} [N.Normal]
    {Z : Type} [AddCommGroup Z] [Module A Z] [Module (ZMod p) Z]
    {U : Sections.Cover A (ZMod p) G Z} {P : Presentation p U.twist N}
    (R : ArrayChart U P) (i : Fin P.n) (X : Submodule A Z)

def encode (V : {Y : Submodule (P.D.K i) (R.Block i) // Invariant Y}) :
    Submodule A Z where
  carrier := R.put i '' (V.val : Set (R.Block i))
  zero_mem' := ⟨0,V.val.zero_mem,by rw [put,Pi.single_zero,map_zero]⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨_,V.val.add_mem hx hy,R.put_add i x y⟩
  smul_mem' := by
    rintro a _ ⟨x,hx,rfl⟩
    exact ⟨_,V.property x hx (P.coefficient i a),R.put_mul i a x⟩

theorem decode (V : {Y : Submodule (P.D.K i) (R.Block i) // Invariant Y}) :
    R.chunk i (R.encode i V) = V.val := by
  ext x
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    rwa [R.at_put]
  · exact fun hx => ⟨_,⟨_,hx,rfl⟩,R.at_put i x⟩

theorem encode_inj : Function.Injective (R.encode i) := by
  intro V W h
  apply Subtype.ext
  rw [← R.decode i V,← R.decode i W,h]

def part : Submodule A Z := R.encode i ⟨R.chunk i X,R.invariant i X⟩

theorem part_read : R.chunk i (R.part i X) = R.chunk i X := R.decode i _

theorem separates {Y : Submodule A Z} (h : ∀ j, R.part j X = R.part j Y) : X = Y := by
  ext z
  rw [R.mem_all X,R.mem_all Y]
  apply forall_congr'
  intro j
  rw [← R.part_read j X,← R.part_read j Y,h j]

end ArrayChart

end Motion
end Blocks

end Mixed
end GI.LogSquared.Positions
end

