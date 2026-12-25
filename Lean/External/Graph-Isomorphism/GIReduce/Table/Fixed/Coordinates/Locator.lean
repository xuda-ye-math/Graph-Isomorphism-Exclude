module

public import GIReduce.Table.Fixed.Coordinates.Price
public import GITheory.Group.Services.Search.Quotient

@[expose] public section

/-!
# Coordinate algorithm with one remaining three-cycle search

Compute the lifted simple element by the quotient algorithm, generate
all copies, and test their common order. The number of searches for a
three-cycle is zero or one. The fixed power charge on the first search
uses the same permutation-group units as the normal splitter.
-/

namespace GI.Tables.Fixed.Joint

open GI.Bound GI.Simple GI.Tables.Fixed.Recognition

variable {H : Type} [Group H] {s d a b N : ℕ}

def Section.seed (x : Section d s H) : x.Seed :=
  letI := x.upperBase.injective.decidableEq
  letI := (Subgroup.nontrivial_iff_ne_bot x.S).mpr x.factor.chief.section_minimal.nontrivial
  let g := x.domain.atom x.upperBase.gens x.upperBase.generated x.project x.onto
    x.relations x.kernel_generated
  ⟨g.val,g.property.1,g.property.2⟩

namespace CoordinateCost

def atom (r : Rates) (s : ℕ) := max 16 (s + 1) ^ (32 + r.operation)

def cost (r : Rates) (a b : ℕ) := (Monomial.mk 0 (32 + r.operation)).plus (Section.Seed.extra a b r)

def rates (r : Rates) (a b : ℕ) := supplement r (cost r a b)

theorem atom_bound (r : Rates) (hn : 16 ≤ N) (hs : s + 1 ≤ N) :
    atom r s ≤ (Monomial.mk 0 (32 + r.operation)).eval (Scales.mk d).P N := by
  rw [Monomial.eval,pow_zero,one_mul]
  exact Nat.pow_le_pow_left (max_le hn hs) _

variable (r : Rates) (hd : 5 ≤ d)
    (bound : SmallPresentations.{0} d (Scales.mk d).P a b) (D : Finder d)

def locate : Locator d a b where
  locate {_H} _ {s} x :=
    let w := x.seed
    let u := w.identify hd bound D
    (u.1,u.2 + (atom r s + w.preparation a b r))

theorem priced (hp : D.Priced r) : (locate r hd bound D).Priced (rates r a b) := by
  intro H _ s x N hn hs _ _
  have h₂ : 2 ≤ N := by omega
  have hP := (Scales.mk d).P_pos
  apply le_trans _ (Monomial.plus_eval r.localPrice.work (cost r a b) hP h₂)
  apply Nat.add_le_add (x.seed.identify_bound hd bound D r hp hn hs)
  apply le_trans _ (Monomial.plus_eval _ _ hP h₂)
  exact Nat.add_le_add (atom_bound r hn hs) (x.seed.preparation_bound r hn hs)

end CoordinateCost

end GI.Tables.Fixed.Joint
