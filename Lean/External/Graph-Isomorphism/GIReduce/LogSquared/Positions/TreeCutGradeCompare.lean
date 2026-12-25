module

public import GIReduce.LogSquared.Positions.TreeCutGrade

@[expose] public section

/-!
# Solve each reached grade over the subgroup from the preceding reply
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Service
variable {K I S : Type} [Group K] [Group S] {T : I → Type} [∀ i, Group (T i)]
    [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    (f : K →* ((∀ i, T i) × S))

variable {p : ℕ} [Fact p.Prime] [Finite K] [DecidableEq K] [Group.IsSolvable S]
    {P : Type} [Fintype P] [DecidableEq P] (D : Domain K P)
    (l : List I) (hl : ∀ i, i ∈ l) (hp : IsPGroup p f.ker)

variable {G : Type} [Group G] [Finite G] (j : G →* K) (hj : Function.Injective j)
    (u : Supply (ZMod p) K)
open GI.LogSquared.Positions.Mixed.Blocks Blocks.Sections
variable {A F Z : Type} [Ring A] [Field F] [Finite F] [Algebra (ZMod p) F] [Algebra F A]
    [AddCommGroup Z] [Module A Z] [Module F Z] [IsScalarTower F A Z]
    [FiniteDimensional F Z]

def gradeCompare {M : Layer A F G} (b : Grade p M) (z : GradeTools b K)
    (s : Passive.Seeds G) :
    On (gradeNet b f) M.labels (finrank (ZMod p) F * M.width) :=
  rename (widen (sweepComponents f D l hl hp j hj u b.blocks z s b.order)
    (grade_price b)) b.exactSet

variable (U : Blocks.Sections.Cover A F G Z) (x y : Z)

abbrev Graded (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F] :=
  ∀ t : U.Ticket x y, Grade p t.input

variable (b : Graded U x y p)

def gradesNet := collect (fun t => gradeNet (b t) f)

def atTicket (z : ∀ t, GradeTools (b t) K) (t : U.Ticket x y) :
    On (gradesNet f U x y b) (U.solutionsAt x y (t.depth+1))
      (finrank (ZMod p) F * gradeDim A Z F t.depth) := by
  let H := Tail.group t.coset
  let E := faithfulDomain j hj D
  let _ := hj.decidableEq
  let s : Passive.Seeds H :=
    ⟨Tail.gens t.coset E.member_iff,Tail.top t.coset E.member_iff,Tail.length t.coset E.member_iff⟩
  let a := gradeCompare f D l hl hp (j.comp H.subtype) (hj.comp Subtype.val_injective)
    u (b t) (z t) s
  exact finish (widen (includePlan (fun i => gradeNet (b i) f) t a)
    (Nat.mul_le_mul_left _ t.input_width.le)) t.lift

end Cut

end Mixed
end GI.LogSquared.Positions
end

