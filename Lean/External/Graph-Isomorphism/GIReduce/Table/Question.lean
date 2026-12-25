module

public import GIReduce.Table.Intersection

@[expose] public section

/-!
# T2. Questions with a single auxiliary factor

The type of a request fixes the original base G. Its one additional group
Z is supplied with a faithful action and generators. The degree guarantee
for Z depends on the original input length. The next request is again over
G, independently of the answers chosen earlier.
-/

namespace GI.Tables

open GI.Faithful GI.Bound

variable {G : Type} [Group G] {d s : ℕ} (R : Numbered d s G)

def addAuxiliary (Z : LocalBase d) : Numbered d (s + Z.degree) (G × Z.group) where
  action := finSumFinEquiv.permCongrHom.toMonoidHom.comp
    ((Equiv.Perm.sumCongrHom _ _).comp (R.action.prodMap Z.group.subtype))
  injective := by
    intro x y h
    have he := Equiv.Perm.sumCongrHom_injective (finSumFinEquiv.permCongrHom.injective h)
    exact Prod.ext (R.injective (congrArg Prod.fst he)) (Z.group.subtype_injective (congrArg Prod.snd he))
  gens := productGenerators R.gens Z.gens
  generated := by
    rw [listGroup_product, R.generated, Z.generated]
    exact top_unique fun _ _ => ⟨Subgroup.mem_top _, Subgroup.mem_top _⟩
  classBound := Wreath.product_class R.classBound Z.classBound

structure Question (d : ℕ) (G : Type) [Group G] where
  extra : LocalBase d
  problem : WreathRequest d (G × extra.group)

namespace Question

variable (q : Question d G)

abbrev Reply := q.problem.Reply

def Good (s : ℕ) (a : q.Reply) := q.problem.Good (s := s + q.extra.degree) a

def measure : ℕ := q.problem.measure (addAuxiliary R q.extra)

def Allowed (b : Monomial) (N : ℕ) : Prop :=
  q.extra.degree ≤ b.eval (Scales.mk d).P (Nat.clog 2 N + 1)

theorem base_once : (addAuxiliary R q.extra).gens.length = R.gens.length + q.extra.gens.length := by
  simp only [addAuxiliary, productGenerators, List.length_append, List.length_map]

theorem degree_eq :
    (q.problem.input (addAuxiliary R q.extra)).degree =
      q.problem.q + q.problem.q * (s + q.extra.degree) := rfl

theorem short : q.problem.q ≤ d := q.problem.short

variable {p : Parameters} (S : Services p d) (e : ℕ)

def solve : Result q.Reply := q.problem.solve (addAuxiliary R q.extra) S e

theorem solve_correct (hc : S.Correct) : q.Good s (q.solve R S e).answer :=
  q.problem.solve_correct _ S e hc

theorem solve_cost (hd : 5 ≤ d) (hc : S.Correct) (hp : S.Priced) :
    (q.solve R S e).tree.cost ≤ (shortWork p e).eval (Scales.mk d).F (q.measure R) :=
  q.problem.solve_cost _ S e hd hc hp

end Question

end GI.Tables
