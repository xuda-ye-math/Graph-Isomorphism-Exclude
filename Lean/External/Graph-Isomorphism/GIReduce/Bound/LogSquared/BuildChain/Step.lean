module

public import GIReduce.Bound.LogSquared.BuildChain.Width

@[expose] public section

/-!
# One chief step with an explicit count of the representatives scanned
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide.BuildChain

open GI.Service GI.Tables.Fixed GI.ChiefStep GI.Vector.Affine.Search
variable {G X : Type} [Group G] [Fintype X] [DecidableEq X] [DecidableEq G]
    (D : Domain G X) (s : List G) (hs : listGroup s = ⊤)
    (B U : Node G (Fintype.card X))

variable [Finite G]

structure Round {n : ℕ} (B : Node G n) where
  result : Link B
  steps : ℕ
  listed : ℕ
  depth : steps ≤ n^2+1
  bound : listed ≤ abelianOrder G

def refineHead (z : B.Head) : Round B := by
  let U := z.upper
  letI := U.included D (B.derivedOver D U s hs)
  if h : U.group ≤ (B.derivedOver D U s hs).group then
    have hp := (B.section_perfect D U s hs).mp h
    have := B.section_nontrivial U z.strict
    have hc := z.kind.resolve_left fun ha =>
      Group.IsPerfect.not_isSolvable (sectionGroup B.group U.group) inferInstance
    exact ⟨⟨U,hc.2⟩,z.steps,0,z.bound,Nat.zero_le _⟩
  else
    have ha := z.kind.resolve_right (fun hp => h ((B.section_perfect D U s hs).mpr hp.1))
    let L := representatives D B U z.strict.le
    have hl : L.reps.length = width D B U := L.length.trans (width_eq D B U z.strict.le).symm
    exact ⟨link D s hs B U z.strict L,z.steps,L.reps.length,z.bound,
      hl.le.trans (width_bound D B U z.strict.le ha)⟩

def advance (hb : B.group ≠ ⊤) : Round B :=
  refineHead D s hs B (B.oneStep D s hs hb)

end GI.LogSquared.Wide.BuildChain
