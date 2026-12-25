module

public import GIReduce.Bound.LogSquared.ScalarTable.Presentation
public import GIReduce.Bound.LogSquared.ScalarTable.Sweep
public import GIReduce.Bound.LogSquared.Wide.Return
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Basic

@[expose] public section

/-!
# A single correlated wreath question for a visible table

Both cosets are extended by the entire denominator at each position.
The first side records the diagonal, so the restricted lift later
returns an actual diagonal element.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ScalarTable
open GI.Faithful GI.Tables GI.Vector.Homogeneous.Terminal
open GI.LogSquared.Wide.Change
variable {G L : Type} [Group G] [Group L] {k s d n : ℕ}
    {R : Numbered k s G} {μ : G →* L} (H : Hint d R μ)
    {t : Tables.Input G} (a : t.Assignment) (hp : 1 ≤ t.rows) (hd : t.rows ≤ d)

def encode (R : Numbered k s G) (n : ℕ) := Wreath.map (Fin n) R.equiv.toMonoidHom

def invisibleRows (n : ℕ) := Wreath.kerGenerators n H.cover.relations

theorem rows_exact (n : ℕ) :
    listGroup (invisibleRows H n) = (Wreath.map (Fin n) H.cover.project).ker :=
  Wreath.kerGenerators_exact _ _ _ (H.cover.denominator_generated.trans H.cover.ker_project.symm)

def common (R : Numbered k s G) (t : Tables.Input G) :=
  (Tables.Input.whole R).project (Tables.diagonal t.action)

theorem full (z : GeneratorCoset (Wreath G (Fin n))) :
    (Wreath.map (Fin n) H.cover.project).ker ≤
      listGroup (send (encode R n) (invisibleRows H n) z).generators := by
  have e := listGroup_append (z.project (encode R n)).generators
    (show List (Wreath R.action.range (Fin n)) from invisibleRows H n)
  exact (rows_exact H n).ge.trans (le_sup_right.trans e.ge)

def question : TopQuestion d where
  J := H.top
  q := t.rows
  positive := hp
  short := hd
  left := send (encode R t.rows) (invisibleRows H t.rows) (common R t)
  right := send (encode R t.rows) (invisibleRows H t.rows) a.coset
  left_full := full H _
  right_full := full H _

def restore (z : (question H a hp hd).Reply) :=
  back (encode R t.rows) (invisibleRows H t.rows) (common R t)
    (Wreath.numbered _ R.action) (question H a hp hd).faithful
    (Wreath.numbered_injective _ _ R.injective) (question H a hp hd).faithful_injective z

end GI.LogSquared.ScalarTable
