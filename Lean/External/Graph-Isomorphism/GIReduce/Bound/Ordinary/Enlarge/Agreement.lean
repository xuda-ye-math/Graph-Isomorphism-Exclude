module

public import GIReduce.Bound.Ordinary.Enlarge.Independent

@[expose] public section

/-!
# Solving the expanded intersection

The binary test is on right actions, hence it uses the inverse of
the prescribed right multiplier. No test for simple row images or
for one common row grouping is needed.
-/

namespace GI.Faithful.Linked.Presented.Side

open GI.Service

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ} {x : Presented d m s k n G Q}
    (A B : x.Side)

open GI.Bound GI.Faithful.Ordinary

variable (u : Perm n)

def agreement : Set (A.Pairs B) :=
  {g | A.point (A.left B g) = B.point (A.right B g) * u}

theorem equalizer : (A.twin B).equalizer 1 u⁻¹ = A.agreement B u := by
  rw [(A.twin B).total_equalizer _ _ (fun t => ⟨x.P.owner t,rfl⟩)]
  ext g
  change (∀ t, (A.point (A.left B g))⁻¹ t = u⁻¹ ((B.point (A.right B g))⁻¹ t)) ↔
    A.point (A.left B g) = B.point (A.right B g) * u
  conv_rhs => rw [← inv_inj,mul_inv_rev,Equiv.Perm.ext_iff]
  rfl

variable {j : Internal d} {F : Frame j} {a : ℕ} {c : Rules} {r : Tables.Rates}
    {p : Monomial} (T : Tables.Reduction r d)
    (H : (A.diagonal B).Limits F c r p a) (f : ∀ y : F.Request c, y.val.Reply)

def expand : Query (fun y : F.Request c => y.val.Reply) (Answer (A.Pairs B)) :=
  letI := (A.pair_injective B).decidableEq
  (A.diagonal B).solve T H (A.passes B) 1 u⁻¹

theorem expand_exact (ht : T.Correct) (hp : T.Priced)
    (hf : ∀ y ∈ (A.expand B u T H).requests f, y.val.Good (f y)) :
    values ((A.expand B u T H).run f) = A.agreement B u := by
  let := (A.pair_injective B).decidableEq
  exact ((A.diagonal B).exact_answer T H (A.passes B) 1 u⁻¹ f ht hp hf).trans (A.equalizer B u)

theorem expand_short :
    Tables.Compact ((s+n)+(s+n)) ((A.expand B u T H).run f) := by
  let := (A.pair_injective B).decidableEq
  exact (A.diagonal B).short T H (A.passes B) 1 u⁻¹ f

theorem expand_price (hd : 5 ≤ d) (hp : T.Priced) :
    (A.expand B u T H).localCost f ≤ (Paired.work r p).eval (Scales.mk d).F j.measure ∧
    ((A.expand B u T H).requests f).length ≤
      (Input.linkedCalls r p).eval (Scales.mk d).P j.measure := by
  let := (A.pair_injective B).decidableEq
  exact (A.diagonal B).priced T H (A.passes B) 1 u⁻¹ f hd hp

end GI.Faithful.Linked.Presented.Side
