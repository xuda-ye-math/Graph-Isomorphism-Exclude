module

public import GIReduce.Bound.LogSquared.Wide.Base
public import GIReduce.Table.One.Size

@[expose] public section

/-!
# One request in the new wreath cover

Compress both sides before reporting the question. The row support
and the exact set of solutions depend only on the generated subgroups.
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Faithful
variable {G L : Type} [Group G] [Group L] {d D q k s : ℕ} {μ : G →* L}

open GI.Tables.Fibers (compress compress_exact)
variable (r : Short D)

def small (x : GeneratorCoset r.Source) : GeneratorCoset r.Source :=
  ⟨compress r.numbered x.generators,x.rep⟩

theorem small_eq (x : GeneratorCoset r.Source) :
    listGroup (small r x).generators = listGroup x.generators := by
  rw [small,compress_exact]

def pack : Short D :=
  { r with
    left := small r r.left
    right := small r r.right
    left_full := by rw [small_eq]; exact r.left_full
    right_full := by rw [small_eq]; exact r.right_full }

theorem pack_admissible (hr : Admissible r d) : Admissible (pack r) d := by
  obtain ⟨W,hw,hs⟩ := hr.rows
  refine ⟨hr.top,hr.base,W,hw,?_⟩
  change joint (small r r.left) (small r r.right) ≤ Star.outerGroup _ W
  rw [joint_le,GeneratorCoset.solutions,GeneratorCoset.solutions,small_eq,small_eq]
  exact (joint_le _ _ _).mp hs

theorem unpack (z : (pack r).Reply) (hz : (pack r).Exact z) : r.Exact z := by
  change (GeneratorCoset.interpret z).solutions =
    (small r r.left).solutions ∩ (small r r.right).solutions at hz
  rw [GeneratorCoset.solutions,GeneratorCoset.solutions,small_eq,small_eq] at hz
  exact hz

namespace Base
variable (C : Base d D μ)
    (a b : GeneratorCoset (Wreath G (Fin q))) (hp : 1 ≤ q) (hq : q ≤ D)

def acquire := pack (C.ticket a b hp hq)

variable (R : Numbered k s G) (rels : List G) (hr : listGroup rels = μ.ker)
    (z : (C.acquire a b hp hq).Reply)

def receive :=
  let r := C.ticket a b hp hq
  Change.restore (Wreath.map (Fin q) C.embed) (C.rels q) a (Wreath.kerGenerators q rels)
    (Wreath.numbered q R.action) r.onSource
    (Wreath.numbered_injective _ _ R.injective) r.onSource_injective z

include hr in
theorem receive_exact (hz : (C.acquire a b hp hq).Exact z) :
    (GeneratorCoset.interpret (C.receive a b hp hq R rels z)).solutions =
      Wreath.map (Fin q) μ ⁻¹' ((a.project (Wreath.map (Fin q) μ)).solutions ∩
        (b.project (Wreath.map (Fin q) μ)).solutions) := by
  let r := C.ticket a b hp hq
  exact Change.restore_exact (Wreath.map (Fin q) C.embed) (Wreath.map (Fin q) C.quotient)
    (C.rels q) (C.rels_eq q) a b _ (C.kernel_eq q) _ (Wreath.kerGenerators_exact q rels μ hr)
    _ r.onSource (Wreath.numbered_injective _ _ R.injective) r.onSource_injective z
    (unpack r z hz)

end Base
end GI.LogSquared.Wide
