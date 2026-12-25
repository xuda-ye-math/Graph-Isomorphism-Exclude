module

public import GIReduce.Algebra.Finite.Cost.Preimage.Additive
public import GIReduce.Algebra.Finite.Affine.Full

@[expose] public section

/-!
# The full-translation branch

On success a separate additive preimage corrects each original generator.
Charge one displacement, its negation, the preimage and one source product
per correction, in addition to the first request at the target.
-/

namespace GI.FiniteAlgebra.AdditiveProgram

open Transport

variable {G X V : Type*} [Group G] {e p : ℕ} [Fintype X] [Fact p.Prime]

abbrev FullReply (G X V : Type*) [Group G] (e p : ℕ) :=
  Duplex.Reply (Reply (G := G) (V := V) (e := e) p) (Both (commutator G) X V e p)

def corrections (V : Type*) (e p : ℕ) [Fact p.Prime] (xs : List X) (t : List (commutator G)) :
    List G → Query (FullReply G X V e p) (List G)
  | [] => .done []
  | g::s =>
    (corrections V e p xs t s).bind fun l =>
    (Duplex.left (read g)).bind fun x =>
    (Duplex.left (neg x)).bind fun y =>
    (Duplex.right (additive e p xs t y)).bind fun z =>
    (Duplex.left (product g ((z.map GeneratorCoset.rep).getD 1).val)).bind fun h =>
      .done (h::l)

def full (e p : ℕ) [Fact p.Prime] (xs : List X) (s : List G) (t : List (commutator G)) (v : V) :
    Query (FullReply G X V e p) (Option (GeneratorCoset G)) :=
  (Duplex.right (additive e p xs t v)).bind fun z => match z with
  | none => .done none
  | some r => (corrections V e p xs t s).bind fun l =>
    .done (some ⟨l ++ r.generators.map (commutator G).subtype,r.rep.val⟩)

def correctionUnits (d b k e p : ℕ) := 1+(1+(units d b k e p+1))
def fullUnits (d b m k e p : ℕ) := units d b k e p + m*correctionUnits d b k e p

variable [DecidableEq G] [DecidableEq X] [AddCommGroup V] [Module (ZMod p) V]
    (a : Coordinates (ZMod p) V) (π : RightAction G X) (xs : List X) (f : G → V)
    (ds : List G) (hd : listGroup ds = commutator G) {b k m : ℕ}

def fullService := Duplex.service (service a f)
    (bothService a (π.comap (commutator G).subtype) (fun g => f g.val))

theorem translation_spec (v : V) (hb : xs.length ≤ b) (hk : ds.length ≤ k) :
    Duplex.Uses (bothService a (π.comap (commutator G).subtype) (fun g => f g.val))
      (additive a.tests.length p xs (asMembers _ ds hd) v)
      (translationFiber a π xs f ds hd v) (units (Fintype.card X) b k a.tests.length p) :=
  additive_spec _ _ _ _ _ _ hb (by simpa only [asMembers,List.length_map,List.length_attach] using hk)

theorem corrections_spec (s : List G) (hb : xs.length ≤ b) (hk : ds.length ≤ k) :
    Duplex.Uses (fullService a π f)
      (corrections V a.tests.length p xs (asMembers _ ds hd) s)
      (s.map fun g => g * (correction f (translationFiber a π xs f ds hd) g).val)
      (s.length * correctionUnits (Fintype.card X) b k a.tests.length p) := by
  unfold fullService
  induction s with
  | nil => exact Duplex.Uses.ret _ _ _
  | cons g s ih =>
    rw [corrections,List.map_cons,List.length_cons,Nat.succ_mul]
    refine ih.bind ?_
    refine ((read_spec a f g).left _).bind ?_
    have hn : Duplex.Uses (service a f) (neg (f g)) (-f g) 1 := ⟨rfl,le_rfl⟩
    refine (hn.left _).bind ?_
    refine ((translation_spec a π xs f ds hd _ hb hk).right _).bind ?_
    exact ⟨rfl,le_rfl⟩

theorem full_spec (s : List G) (v : V) (hb : xs.length ≤ b) (hm : s.length ≤ m)
    (hk : ds.length ≤ k) :
    Duplex.Uses (fullService a π f) (full a.tests.length p xs s (asMembers _ ds hd) v)
      (Transport.full f s (translationFiber a π xs f ds hd) v)
      (fullUnits (Fintype.card X) b m k a.tests.length p) := by
  unfold full fullUnits fullService Transport.full
  refine ((translation_spec a π xs f ds hd _ hb hk).right _).bind ?_
  cases translationFiber a π xs f ds hd v with
  | none => exact Duplex.Uses.ret _ _ _
  | some r =>
    refine ((corrections_spec a π xs f ds hd s hb hk).relax (Nat.mul_le_mul_right _ hm)).bind
      (b := 0) ?_
    exact Duplex.Uses.ret _ _ _

end GI.FiniteAlgebra.AdditiveProgram
