module

public import GIE.Nested.Compare

@[expose] public section

/-! # Two complete comparisons, first on the union and then on its names -/

noncomputable section
namespace GIE.Nested

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Columns GIE.Transport GIE.Wire Equiv
open GIE.Records GIE.Records.Weighted

variable {u c : ℕ}

open GI.RAM.First.Quartic.Inflation

structure Request where
  v : ℕ
  t : ℕ
  u : ℕ
  c : ℕ
  G : Type
  [group : Group G]
  [decide : DecidableEq G]
  D : Acting G v t
  ρ : G →* Perm (Fin u)
  μ : G →* Perm (Fin c)
  X : Data c u
  Y : Data c u

attribute [instance] Request.group Request.decide

namespace Request

variable (q : Request)

def input :=
  Codec.nat.put q.t ++ (Codec.nat.put q.v ++ (Codec.nat.put q.u ++ (Codec.nat.put q.c ++
    pair ((Codec.permutation q.v).list.put (q.D.gens.map q.D.embedding))
    (pair ((Codec.permutation q.u).list.put (q.D.gens.map q.ρ))
    (pair ((Codec.permutation q.c).list.put (q.D.gens.map q.μ))
    (pair (records (word rawWord) q.X) (records (word rawWord) q.Y)))))))

def solutions := {a | carries (content q.X) (content q.Y) (change (q.μ a) (q.ρ a))}

def first : Subsets.Request :=
  ⟨q.v,q.t,q.u,q.G,q.D,q.ρ,union q.X,union q.Y⟩

theorem need : q.solutions ⊆ q.first.solutions := fun _ e => necessary e

end Request

structure Live where
  q : Request
  z : GeneratorCoset q.G
  eq : z.solutions = q.first.solutions

namespace Live

variable (y : Live)

abbrev H := listGroup y.z.generators
abbrev data := y.q.D.restrict y.z.generators
abbrev ρ := y.q.ρ.comp y.H.subtype
abbrev μ := y.q.μ.comp y.H.subtype
abbrev A := union y.q.X

theorem old : move y.A.family (y.q.ρ y.z.rep) = (union y.q.Y).family := by
  change y.z.rep ∈ y.q.first.solutions
  rw [← y.eq]
  exact mem_rightSet_self _ _

theorem keeps (a : y.H) : move y.A.family (y.ρ a) = y.A.family := by
  have e : move y.A.family (y.q.ρ (a.val * y.z.rep)) = (union y.q.Y).family :=
    Fiber.in_old y.eq a
  rw [map_mul,move_mul,← y.old] at e
  exact (act (y.q.ρ y.z.rep)).injective e

def second : Rows where
  v := y.q.v
  t := y.q.t
  u := y.q.c + y.A.names.length
  G := y.H
  D := y.data
  ρ := parallel y.μ (induced y.A y.ρ y.keeps)
  X := (content y.q.X).map (Weighted.map (encode y.A 1 1))
  Y := (content y.q.Y).map (Weighted.map (encode y.A (y.q.μ y.z.rep) (y.q.ρ y.z.rep)))

theorem exact : y.second.solutions =
    {a : y.H | a.val * y.z.rep ∈ y.q.solutions} := by
  apply Set.ext
  intro a
  change _ ↔ carries _ _ (change (y.q.μ (a.val * y.z.rep)) (y.q.ρ (a.val * y.z.rep)))
  rw [map_mul,map_mul]
  exact compare y.q.X y.q.Y y.ρ y.μ y.keeps _ _ y.old a

def input := pair y.q.input (Solvable.reply y.q.D.embedding (some y.z))

def update (S : CoprimeSolver) :=
  Solvable.reply y.q.D.embedding
    ((y.second.solve S).answer.map (Fiber.place y.H.subtype y.z.rep))

end Live

namespace Request
variable (q : Request)

def solve (S : CoprimeSolver) : Fiber q.solutions (q.v*q.v) :=
  (q.first.solve S).refine q.need fun z e =>
    let y := Live.mk q z e
    (y.second.solve S).ofEq y.exact

def output (S : CoprimeSolver) := Solvable.reply q.D.embedding (q.solve S).answer

end Request

end GIE.Nested
