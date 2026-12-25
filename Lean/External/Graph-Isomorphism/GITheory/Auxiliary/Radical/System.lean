module

public import GITheory.Auxiliary.Radical.Affine
public import GITheory.Auxiliary.Residue.Recenter

@[expose] public section

/-!
# The two input families define the source lifts

The layer label group is the original direct product. This wrapper
retains a chosen lift for each pair of permutations and accounts
for all other lifts via the matched coefficient ring.
-/

noncomputable section

namespace GI.Auxiliary.Radical

open Module MulOpposite GI.FiniteAlgebra GI.Auxiliary.Residue

variable {F M : Type*} [Field F] [Ring M] [Algebra F M]

namespace Layer

variable {G H : Type*} [Group G] [Group H] (L : Layer F M)

structure System (G H : Type*) [Group G] [Group H] where
  left : Family F G M
  right : Family F H M
  first : left.coeff = L.first
  second : right.coeff = L.second

namespace System

variable {L} (S : L.System G H)

def valid (a : G × H) (g : L.motions) :=
  S.left.allows a.1 (L.P g) ∧ S.right.allows a.2 (L.B g)

variable [Finite M] {a : G × H} {g : L.motions}

def make (p b : Mˣ) (hp : S.left.allows a.1 p) (hb : S.right.allows a.2 b)
    (e : L.before p.val = L.before b.val) : L.motions :=
  ⟨(p,b),by rw [← S.first]; exact S.left.normalizes hp,
    by rw [← S.second]; exact S.right.normalizes hb,e⟩

def lifts (pick : ∀ a, {g // S.valid a g}) : L.Lifts (G × H) where
  valid := S.valid
  mul := by
    intro c d h k hh hk
    rw [valid,map_mul,map_mul]
    exact ⟨S.left.times hh.1 hk.1,S.right.times hh.2 hk.2⟩
  inv := by
    intro c h hh
    rw [valid,map_inv,map_inv]
    exact ⟨S.left.inverse hh.1,S.right.inverse hh.2⟩
  kernel h := by
    change S.left.allows 1 (L.P h) ∧ S.right.allows 1 (L.B h) ↔ _
    rw [S.left.one_iff,S.right.one_iff,S.first,S.second]
    rfl
  choose a := (pick a).val
  full a := (pick a).property

variable (t : L.Target)

omit [Finite M] in
theorem before_of_after {p b : Mˣ} (he : L.after p.val = L.after (b*t.u).val) :
    L.before p.val = L.before b.val := by
  have ht := L.forget he
  rwa [Units.val_mul,map_mul,t.normalized,mul_one] at ht

theorem after_iff (pick : ∀ a, {g // S.valid a g}) (a : G × H) :
    S.left.congruent S.right L.after t.u a ↔ (S.lifts pick).exact t a := by
  constructor
  · rintro ⟨p,b,hp,hb,he⟩
    exact ⟨S.make p b hp hb (before_of_after t he),⟨hp,hb⟩,he⟩
  · rintro ⟨h,hh,he⟩
    exact ⟨L.P h,L.B h,hh.1,hh.2,he⟩

theorem physical {p b : Mˣ} (hp : S.left.allows a.1 p) (hb : S.right.allows a.2 b)
    (he : p = b*t.u) :
    ∃ h, S.valid a h ∧ t.next h ∧ L.P h = p ∧ L.B h = b :=
  ⟨S.make p b hp hb (before_of_after t (congrArg (fun z : Mˣ => L.after z.val) he)),
    ⟨hp,hb⟩,congrArg (fun z : Mˣ => L.after z.val) he,rfl,rfl⟩

end System

end Layer

end GI.Auxiliary.Radical
