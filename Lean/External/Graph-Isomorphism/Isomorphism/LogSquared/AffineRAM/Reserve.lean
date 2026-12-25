module

public import Isomorphism.LogSquared.ProjectionRAM.ModuleAnswer
public import GIMachine.Quartic.Affine.Descent.Bounds

@[expose] public section

/-! # A polynomial local tape bound for every affine descendant -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ProjectionRAM.ModuleStep
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.LogSquared.Feedback GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Quartic.Inflation.Affine.Descent (Problem Positive Leaf)
open GI.RAM.First.Quartic.Inflation.Solvable (reply)
variable {α : Type} {Γ : Formula.Context α} {j : ℕ}
    {K : GI.LogSquared.Cyclic.Block}

open GI.Vector.Affine GI.Tables GI.Quartic GI.Quartic.Inflation
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine
set_option maxRecDepth 4400
set_option maxHeartbeats 800000
namespace Reserve

variable (z : Problem j)
def base := z.d + z.N + 2
theorem two : 2 ≤ base z := by unfold base; omega
theorem large : z.N ≤ base z := by unfold base; omega
theorem prime_bound : z.p + 1 ≤ base z := by
  have := z.h.characteristic
  unfold base
  omega

theorem degree_bound : z.m ≤ (base z)^6 :=
  z.view.size.symm.le.trans (z.h.degree.trans (Nat.pow_le_pow_left (large z) 6))

theorem width_bound : z.M.width ≤ (base z)^6 :=
  z.h.width.trans (Nat.pow_le_pow_left (large z) 6)

theorem size_bound : z.m+1 ≤ (base z)^7 :=
  Size.add (two z) (degree_bound z) (Nat.one_le_pow _ _ (by have := (two z); omega))

theorem input_bound : z.input.length ≤ (base z)^193 := by
  have ht := (two z)
  have hp := Size.up ht (Size.one (prime_bound z)) (by decide : 1 ≤ 12)
  have hm := Size.up ht (size_bound z) (by decide : 7 ≤ 12)
  have hw := Size.up ht (Size.add ht (width_bound z) (Nat.one_le_pow _ _ (by omega)))
    (by decide : 7 ≤ 12)
  have hg := z.h.gens.trans (Nat.pow_le_pow_left (large z) 12)
  have h := packet_bound z.u z.x (ht.trans (Nat.le_self_pow (by decide) _)) hp hm hw hg
  rw [← pow_mul] at h
  have hn := Size.add ht (Size.one (large z)) (Size.one (by omega : 1 ≤ (base z)))
  rw [Problem.input,List.length_append,Codec.nat_length]
  have left := Size.plus ht hn h
  exact left

theorem perm_bound (g : z.M.G) :
    ((Codec.permutation z.m).put (z.u g)).length ≤ (base z)^14 := by
  rw [show 14 = 7*2 from rfl,pow_mul]
  exact Size.permutation (size_bound z) _

theorem reply_bound (a : z.x.Reply) :
    (Solvable.reply z.u a.answer).length ≤ (base z)^29 := by
  have ht := (two z)
  cases he : a.answer with
  | none => exact Nat.one_le_pow _ _ (by omega)
  | some b =>
    have hl := a.short b he
    rw [Nat.card_eq_fintype_card,z.view.size] at hl
    have hg := hl.trans (Size.mul (degree_bound z) (degree_bound z))
    have hw := Size.list (Codec.permutation z.m) (b.generators.map z.u) ht
      (by rw [List.length_map]; exact hg : (b.generators.map z.u).length ≤ (base z)^12)
      (by decide : 1 ≤ 14) (fun g h => by
        obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
        exact perm_bound z y)
    change (true :: ((Codec.permutation z.m).list.put (b.generators.map z.u) ++
      (Codec.permutation z.m).put (z.u b.rep))).length ≤ _
    rw [List.length_cons,List.length_append]
    have hh := Size.plus ht hw (perm_bound z b.rep)
    exact Size.add ht hh (Nat.one_le_pow _ _ (by omega))

end Reserve

end GI.LogSquared.ProjectionRAM.ModuleStep
end
