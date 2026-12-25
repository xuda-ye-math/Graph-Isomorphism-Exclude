module

public import GIReduce.Bound.Intersection.Numbered
public import GITheory.Bound.Intersection.Short

@[expose] public section

/-!
# Constructing the faithful diagonal query

Only the local wreath square is numbered for recursion. The restricted
kernel generators and lifts used below stay with the calling procedure.
-/

namespace GI.Faithful.Short

variable {d : ℕ} (r : Short d)

def square : Numbered d r.squareDegree (r.Local × r.Local) where
  action := Wreath.square (Wreath.numbered r.q r.B.group.subtype)
  injective := Wreath.square_injective _ (Wreath.numbered_injective _ _ r.B.group.subtype_injective)
  gens := productGenerators r.localGens r.localGens
  generated := by
    rw [listGroup_product, r.localGens_spec]
    exact top_unique fun _ _ => ⟨Subgroup.mem_top _, Subgroup.mem_top _⟩
  classBound := Wreath.product_class r.local_class r.local_class

/-- These are ordinary image/kernel data for individual subgroups. -/
structure Maps where
  left : Lifts r.first (listGroup r.left.generators)
  right : Lifts r.first (listGroup r.right.generators)
  pull : ∀ p : GeneratorCoset (r.Source × r.Source),
    Lifts (r.second.prodMap r.second) (listGroup p.generators)

abbrev topDegree := r.q + r.q * r.J.degree
abbrev localDegree := r.q + r.q * r.B.degree
abbrev sourceDegree := r.topDegree + r.localDegree

def onTop : r.Top →* Perm r.topDegree := Wreath.numbered r.q r.J.cover.group.subtype

def onLocal : r.Local →* Perm r.localDegree := Wreath.numbered r.q r.B.group.subtype

theorem onTop_injective : Function.Injective r.onTop :=
  Wreath.numbered_injective _ _ r.J.cover.group.subtype_injective

theorem onLocal_injective : Function.Injective r.onLocal :=
  Wreath.numbered_injective _ _ r.B.group.subtype_injective

def onSource : r.Source →* Perm r.sourceDegree :=
  finSumFinEquiv.permCongrHom.toMonoidHom.comp
    ((Equiv.Perm.sumCongrHom _ _).comp
      ((r.onTop.comp r.first).prod (r.onLocal.comp r.second)))

theorem onSource_injective : Function.Injective r.onSource := by
  intro x y h
  have he := Equiv.Perm.sumCongrHom_injective (finSumFinEquiv.permCongrHom.injective h)
  exact r.joint_injective (Prod.ext (r.onTop_injective (congrArg Prod.fst he))
    (r.onLocal_injective (congrArg Prod.snd he)))

/-- The stabilizer chain supplies all three restricted lift routines. -/
def computed : r.Maps where
  left := Lifts.compute r.onSource r.onTop r.onSource_injective r.onTop_injective
    r.first r.left.generators
  right := Lifts.compute r.onSource r.onTop r.onSource_injective r.onTop_injective
    r.first r.right.generators
  pull p := Lifts.compute (Wreath.square r.onSource) r.square.action
    (Wreath.square_injective _ r.onSource_injective) r.square.injective
    (r.second.prodMap r.second) p.generators

variable (maps : r.Maps)

def paired (z : GeneratorCoset r.Top) : GeneratorCoset (r.Source × r.Source) :=
  Paired.liftPair r.first r.left r.right maps.left maps.right z

def diagonalInput (z : GeneratorCoset r.Top) : Input d :=
  r.square.request ((r.paired maps z).project (r.second.prodMap r.second))
    (Paired.diagonalCoset r.localGens)

theorem diagonal_degree (z : GeneratorCoset r.Top) :
    (r.diagonalInput maps z).degree = 2 * r.q * (r.B.degree + 1) := r.squareDegree_eq

theorem diagonal_size (z : GeneratorCoset r.Top) :
    (r.diagonalInput maps z).measure ≤ (r.squareDegree + 2) ^ 5 :=
  r.square.request_length _ _

def restore (z : GeneratorCoset r.Top) (ans : (r.diagonalInput maps z).Reply) : r.Reply :=
  Paired.finish r.second (r.paired maps z) (maps.pull _) (r.square.recover ans)

theorem reject (hz : r.topQuestion.Exact none) : r.Exact none :=
  (Paired.failed_first r.first r.left r.right hz.symm).symm

theorem restore_exact (z : GeneratorCoset r.Top) (hz : r.topQuestion.Exact (some z))
    (ans : (r.diagonalInput maps z).Reply) (ha : (r.diagonalInput maps z).Good ans) :
    r.Exact (r.restore maps z ans) :=
  Paired.finish_exact r.first r.second r.left r.right r.joint_injective
    (r.paired maps z) (Paired.liftPair_exact _ _ _ maps.left maps.right hz)
    (maps.pull _) _ r.localGens_spec (r.square.recover_exact _ _ ans ha)

end GI.Faithful.Short
