module

public import GIReduce.Bound.LogSquared.Wide.Restore
public import GIReduce.Bound.LogSquared.Wide.Width

@[expose] public section

/-!
# A change of cover for the base of a table

The same map serves every row. Its composite downstairs detects the
original kernel. In particular a restricted subgroup need not have
independent projections onto the two factors.
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Faithful
variable {G L : Type} [Group G] [Group L] {d D q k s : ℕ} {μ : G →* L}

structure Base (d D : ℕ) (μ : G →* L) where
  J : TopBase D
  B : LocalBase D
  top : GammaHat d J.cover.denote
  localBound : GammaHat d B.group
  embed : G →* J.cover.group × B.group
  kernel : μ.ker = ((J.cover.project.prodMap (MonoidHom.id B.group)).comp embed).ker

namespace Base
variable (C : Base d D μ)
    (a b : GeneratorCoset (Wreath G (Fin q))) (hp : 1 ≤ q) (hq : q ≤ D)

abbrev quotient := C.J.cover.project.prodMap (MonoidHom.id C.B.group)
def rels (q : ℕ) := Wreath.kerGenerators q
  (productGenerators C.J.cover.relations ([] : List C.B.group))

theorem rels_eq (q : ℕ) : listGroup (C.rels q) = (Wreath.map (Fin q) C.quotient).ker := by
  apply Wreath.kerGenerators_exact
  rw [listGroup_product,C.J.cover.denominator_generated,
    show listGroup ([] : List C.B.group) = ⊥ by simp [listGroup]]
  ext g
  change g.1 ∈ C.J.cover.denominator ∧ g.2 ∈ (⊥ : Subgroup C.B.group) ↔
    (C.J.cover.project g.1,g.2) = (1,1)
  rw [Subgroup.mem_bot,Prod.mk.injEq,← MonoidHom.mem_ker,C.J.cover.ker_project]

theorem kernel_eq (q : ℕ) :
    (Wreath.map (Fin q) μ).ker =
      ((Wreath.map (Fin q) C.quotient).comp (Wreath.map (Fin q) C.embed)).ker := by
  change _ = (Wreath.map (Fin q) (C.quotient.comp C.embed)).ker
  ext x
  rw [Wreath.map_kernel,Wreath.map_kernel,C.kernel]

def operand := Change.send (Wreath.map (Fin q) C.embed) (C.rels q) a

theorem contains :
    (Wreath.map (Fin q) C.quotient).ker ≤ listGroup (C.operand a).generators := by
  rw [operand,Change.send,Change.close,listGroup_append,C.rels_eq]
  exact le_sup_right

def ticket : Short D where
  J := C.J
  B := C.B
  q := q
  positive := hp
  short := hq
  left := C.operand a
  right := C.operand b
  left_full := C.contains a
  right_full := C.contains b

variable (W : Subgroup (Equiv.Perm (Fin q)))

theorem inside (ha : Star.Inside W a) : Star.Inside W (C.operand a) := by
  refine ⟨?_,ha.2⟩
  rw [operand,Change.send,Change.close,listGroup_append,C.rels_eq,
    GeneratorCoset.project,listGroup_map]
  refine sup_le ?_ (Star.ker_le W _)
  rintro _ ⟨g,hg,rfl⟩
  exact ha.1 hg

theorem admissible (hw : GammaHat d W) (ha : Star.Inside W a) (hb : Star.Inside W b) :
    Admissible (C.ticket a b hp hq) d :=
  of_cosets _ C.top C.localBound W hw (C.inside a W ha) (C.inside b W hb)

end Base
end GI.LogSquared.Wide
