module

public import GIReduce.Abelian.Preliminary.Quartic.Paired.Read

@[expose] public section

/-!
# An explicit copy of the paired chart

The chart is rebuilt with two restrictions of a block permutation.
All raw operations agree with the abstract numbered chart. In
particular, querying the top and projecting a computed generator list
do not require choosing a lift in a quotient.
-/

namespace GI.Abelian.Preliminary.Paired

open GI.Faithful

variable {n t : ℕ} {H : Subgroup (Perm n)} {G : Type} [Group G]
    (q : H →* G) (Z : Subgroup G) [Z.Normal]

def visible : carrier q Z →* H × H where
  toFun := decode q Z
  map_one' := by rw [decode_eq,map_one]
  map_mul' x y := by rw [decode_eq,decode_eq,decode_eq,map_mul]

theorem visible_eq : visible q Z = read q Z :=
  MonoidHom.ext (decode_eq q Z)

theorem projection_eq (p : GeneratorCoset (carrier q Z)) :
    p.project (visible q Z) = p.project (read q Z) := by
  rw [visible_eq]

variable {Q : Subgroup (Perm t)} {I : Type} (C : Cover.Chart H Q I n)
    (W : List H) (hw : listGroup W = Z.comap q)

def explicitChart : Cover.Chart (carrier q Z) Q I (n+n) where
  view := view q Z
  top := C.top.comp ((MonoidHom.fst H H).comp (visible q Z))
  roots := generators q Z C W hw C.roots
  generated := by rw [generators_eq,C.generated,MonoidHom.comap_ker,visible_eq]
  invisible := invisible q Z C W hw
  clip := clipBlocks q Z C W hw
  rows := C.rows
  complete := C.complete

theorem explicitChart_eq : explicitChart q Z C W hw = chart q Z C W hw := by
  have hc : clipBlocks q Z C W hw = clip q Z C W hw :=
    funext fun b => funext fun x => clipBlocks_eq q Z C W hw b x
  unfold explicitChart
  simp only [visible_eq,hc]
  rfl

end GI.Abelian.Preliminary.Paired
