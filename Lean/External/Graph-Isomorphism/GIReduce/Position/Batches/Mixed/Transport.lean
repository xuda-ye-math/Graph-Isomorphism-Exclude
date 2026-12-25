module

public import GIReduce.Position.Batches.Mixed.Executed
public import GIReduce.Position.Batches.Mixed.LocalBound
public import GIReduce.Position.Batches.Mixed.Letters

@[expose] public section

/-!
# Mixed vector transport with explicit recursive input generation

Each procedure returns a complete, short generator coset, including
failure. The numerical bounds count executed dialogue requests. The
cost of implementing each elementary group or linear operation, and
all local arithmetic and enumeration, remains separate.
-/

noncomputable section

namespace GI.Position.Batches.Mixed

open Module BudgetTest Primitive GI.FiniteAlgebra.Transport

universe u v w
variable {G P : Type} {ι : Type v} {F : Type w} {s t ℓ : ℕ}
  [Group G] [DecidableEq ι] [Field F] [Fintype P] [DecidableEq P]
  [DecidableEq G] [DecidableEq F] [Finite G] [Finite F]
  (ops : Operations.{u} P F)
  {c k : ℕ} [Fact c.Prime] [Algebra (ZMod c) F] (e : Basis (Fin k) (ZMod c) F)

def letterRule (s : ℕ) : CoverRule.{u} G ι P F (height s) := fun N => N.batches (letterSize s)
def localRule : CoverRule.{u} G ι P F t := fun N => N.selected

theorem letter_transport (N : Node.{u} G ι P F (height s)) (hs : 0 < s) (hd : N.degree ≤ s) :
    let p := (letterRule s : CoverRule.{u} G ι P F (height s))
    let h := hd.trans (height_bound s).le
    let a := (p.execute ops e (height_pos _) N h).answer
    answers a = N.solutions ∧ Short a ∧
      p.requests ops e (height_pos _) ⟨N,h⟩ ≤ 2^((2*alternatingConstant + 2700)*s*height (height s)) := by
  intro p h a
  let r := p.execute ops e (height_pos _) N h
  refine ⟨r.sound,r.short,?_⟩
  rw [CoverRule.requests_eq]
  exact Recipe.letters_work ops e ⟨N,h⟩ hs hd

theorem local_transport (N : Node.{u} G ι P F (ℓ+height s)) (hl : 0 < ℓ)
    (hd : N.degree ≤ s) (hg : Pick.SimpleBound ℓ (N.A.outer N.η).range) :
    let p := (localRule : CoverRule.{u} G ι P F (ℓ+height s))
    let ht : 0 < ℓ+height s := Nat.add_pos_left hl _
    let h := hd.trans ((height_bound s).le.trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left _ ℓ)))
    let a := (p.execute ops e ht N h).answer
    answers a = N.solutions ∧ Short a ∧
      p.requests ops e ht ⟨N,h⟩ ≤ 2^(((2*localScale+245)*4097)*(s+ℓ^3)) := by
  intro p ht h a
  let r := p.execute ops e ht N h
  refine ⟨r.sound,r.short,?_⟩
  rw [CoverRule.requests_eq]
  exact Recipe.local_requests ops e ht ⟨N,h⟩ hg hl hd rfl

end GI.Position.Batches.Mixed
