module

public import GIReduce.Algebra.Finite.Cost.Preimage.Coordinates
public import GIReduce.Algebra.Finite.Cost.Permutation.Paired

@[expose] public section

/-!
# Additive preimages with coordinate and paired sifting charges
-/

namespace GI.FiniteAlgebra.AdditiveProgram

open Transport

variable {G X V : Type*} {e p : ℕ}

abbrev Both (G X V : Type*) (e p : ℕ) :=
  Duplex.Reply (Reply (G := G) (V := V) (e := e) p)
    (PermutationProgram.PairReply G (VectorGroup e p) X (Fin e × ZMod p))

variable [Fintype X] [Fact p.Prime]

def additive [One G] (e p : ℕ) [Fact p.Prime] (xs : List X) (s : List G) (v : V) :
    Query (Both G X V e p) (Option (GeneratorCoset G)) :=
  (Duplex.left (pairs s)).bind fun l =>
  (Duplex.left (vector v)).bind fun y =>
    Duplex.right (PermutationProgram.paired xs (additivePoints e p) l y)

def units (d b k e p : ℕ) :=
  k*(1+e) + (e + PermutationProgram.pairedUnits d (e*p) b (e*p) k)

variable [Group G] [DecidableEq G] [DecidableEq X] [AddCommGroup V] [Module (ZMod p) V]
    (a : Coordinates (ZMod p) V) (π : RightAction G X) (xs : List X) (f : G → V)

def bothService := Duplex.service (service a f)
    (PermutationProgram.pairService π (translations a.tests.length p))

theorem additive_spec (s : List G) (v : V) {b k : ℕ} (hb : xs.length ≤ b) (hk : s.length ≤ k) :
    Duplex.Uses (bothService a π f) (additive a.tests.length p xs s v)
      (additiveFiber a π xs s f v) (units (Fintype.card X) b k a.tests.length p) := by
  unfold bothService additive units additiveFiber Transport.additive
  refine (((pairs_spec a f s).relax (Nat.mul_le_mul_right _ hk)).left _).bind ?_
  refine ((vector_spec a f v).left _).bind ?_
  have h := PermutationProgram.paired_spec π (translations a.tests.length p)
    xs (additivePoints a.tests.length p) (s.map fun g => (g,probe a (f g))) (probe a v)
    hb (additivePoints_length _ _).le (by simpa only [List.length_map] using hk)
  rw [Fintype.card_prod,Fintype.card_fin,ZMod.card] at h
  exact h.right _

theorem additive_correct (s : List G) (v : V) (hπ : Function.Injective π.toPerm)
    (hx : ∀ x, x ∈ xs) (hs : listGroup s = ⊤) (ha : ∀ g h, f (g*h) = f g + f h) :
    answers ((additive a.tests.length p xs s v).run (bothService a π f)) = {g | f g = v} := by
  rw [(additive_spec a π xs f s v le_rfl le_rfl).run]
  exact additiveFiber_exact a π xs s f v hπ hx hs ha

end GI.FiniteAlgebra.AdditiveProgram
