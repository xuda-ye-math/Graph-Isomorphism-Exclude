module

public import GIReduce.Bound.LogSquared.VisibleTable.Lift

@[expose] public section

/-!
# Keeping the diagonal constraint when only the opposite coset is full
-/
noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.OneSided
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables GI.Tables.Fixed
open GI.Vector.Homogeneous.Terminal
variable {d w u N k s n m : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G L H : Type} [Group G] [Group L] [Group H] {R : Numbered k s G}
    {μ : G →* L}
variable {D q : ℕ} (C : Base d D μ) (a b : GeneratorCoset (Wreath G (Fin q)))
    (hp : 1 ≤ q) (hq : q ≤ D) (R : Numbered k s G)
    (z : (C.acquire a b hp hq).Reply)

/-- Return the elements of the first operand itself. Adding independent
kernel elements here could destroy its diagonal condition. -/
def recover :=
  let r := C.ticket a b hp hq
  Change.back (Wreath.map (Fin q) C.embed) (C.rels q) a
    (Wreath.numbered q R.action) r.onSource
    (Wreath.numbered_injective _ _ R.injective) r.onSource_injective z

theorem exact_recovery (hb : (Wreath.map (Fin q) μ).ker ≤ listGroup b.generators)
    (hz : (C.acquire a b hp hq).Exact z) :
    (GeneratorCoset.interpret (recover C a b hp hq R z)).solutions = b.solutions ∩ a.solutions := by
  let r := C.ticket a b hp hq
  let θ := Wreath.map (Fin q) C.embed
  let π := Wreath.map (Fin q) C.quotient
  have he := Change.back_exact θ π (C.rels q) (C.rels_eq q) a b
    (Wreath.numbered q R.action) r.onSource
    (Wreath.numbered_injective _ _ R.injective) r.onSource_injective z (unpack r z hz)
  have hl : (π.comp θ).ker ≤ listGroup b.generators := (C.kernel_eq q).symm.le.trans hb
  refine he.trans ?_
  rw [← GeneratorCoset.project_correct,preimage_full _ _ hl,Set.inter_comm]

end GI.LogSquared.Wide.OneSided
end
