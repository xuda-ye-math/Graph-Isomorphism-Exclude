module

public import GIMachine.First.Quartic.Restriction.Request

@[expose] public section

/-!
# Wire format of a sparse label plan

The two permutation actions and the parent map are shared by all terminal
nodes. A point therefore needs just its index. A grouping stores the
intermediate generators first. A refinement only frames the local data,
so the child contributes its actual length once.
-/

namespace GI.RAM.First.Quartic.LabelScheme

open GI.Tables GI.Tables.Label GI.Faithful
open First.Labels

variable {H : Type} [Group H] {d s n m : ℕ} (R : Numbered d s H)

def pointWord (i : ℕ) : Bits := Codec.nat.put 0 ++ Codec.nat.put i

def groupWord (middle lo hi : Bits) : Bits :=
  Codec.nat.put 1 ++ pair middle (pair lo hi)

def refineWord (data child : Bits) : Bits :=
  Codec.nat.put 2 ++ pair data child

def profile : {M K : Subgroup H} → Scheme H M K → Bits
  | _, _, .point p => pointWord p.atPoint.val
  | _, _, .group l _ low high =>
    groupWord (Restriction.groupData R l) (profile low) (profile high)
  | _, _, .refine e child => refineWord (Restriction.refineData R e) (profile child)

variable {ρ : RightAction H (Fin n)} {σ : RightAction H (Fin m)} (P : Layer ρ σ)

def Native : {M K : Subgroup H} → Scheme H M K → Prop
  | M, K, .point p =>
    ∃ (x : Fin n) (fix : M ≤ ρ.stabilizer x) (detect : K ⊓ ρ.stabilizer x ≤ M),
      p = ⟨n,ρ,x,fix,detect,m,σ,P⟩
  | _, _, .group _ _ low high => Native low ∧ Native high
  | _, _, .refine _ child => Native child

end GI.RAM.First.Quartic.LabelScheme
