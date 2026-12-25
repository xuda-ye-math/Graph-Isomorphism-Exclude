module

public import GIReduce.Bound.LogSquared.Stages.Stamped
public import GIReduce.Abelian.Types.Ordinary.Quartic.Replay

@[expose] public section

/-!
# Totalizing a principal chart outside the domain of legal histories

The total extension is for the abstract recurrence. On each prefix
with correct non-preliminary answers the extension reduces to the
actual chart. Only this latter action needs a machine realization.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Stages
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track
open scoped IsMulCommutative GI.Faithful.Layer.Slice
universe i
variable {d w u a b k m e work calls : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    {X : Tariff.Auxiliary.{i}}
open GI.Faithful.Ordinary.Elementary
attribute [local instance] Task.finiteImage Task.typeDecidable Task.typeFintype

variable (v : Principal.Packet R e hd)
open GI.Abelian.Preliminary GI.Vector.Affine.Frame.Types GI.Abelian.Types
variable (b₀ : Tables.Answer (v.item.task.Γ v.frame))
    (a₀ : v.item.task.PrincipalRequest v.frame v.item.inside v.live)
    (ha : v.item.task.LinearFits v.frame v.item.inside v.live a₀)
    (h : Track.Reaches R e (v.item.task.preliminaryState v.frame v.item.inside v.live))
    (go : Route v X c w u (.preliminary b₀ a₀ ha) h)



variable (main : GI.CFSG) (r : Reserve R e c u) (a fee : ℕ)
    (budget : Track.returnCost j e a + fee + fee ≤ work) (one : 1 ≤ calls)
    (start : ProbeValid v b₀ → linearStart v b₀ a₀ ha h go work calls)

open _root_.Classical in
def history : linearPlan v b₀ a₀ ha h go work calls := by
  by_cases hb : ProbeValid v b₀
  · exact stamped v b₀ a₀ ha h go main r a fee budget one hb (start hb)
  refine { guard := fun _ => True, piece := ?_, inside := fun _ _ _ => trivial }
  intro s
  let z : s.Reply := match s with
    | .matching _ => none
    | .ordinary _ => none
    | .centers _ => none
  exact Fragment.terminal go (.done z) (fun _ _ _ hg => (hb hg.1).elim)
    (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)

theorem history_eq (hb : ProbeValid v b₀) :
    history v b₀ a₀ ha h go main r a fee budget one start =
      stamped v b₀ a₀ ha h go main r a fee budget one hb (start hb) := by
  simp only [history, dite_eq_left hb]

variable (x : v.item.task.leaf.frame.V)
    (f : v.item.task.MarkedService v.frame v.item.inside v.live)
    (ok : ∀ t ∈ (v.item.task.runStamped v.frame v.item.inside v.live v.exact x).requests f,
      (∀ y b, t ≠ (.preliminary y,b)) →
      v.item.task.markGood v.frame v.item.inside v.live t (f t))
    (seen : (.preliminary a₀,b₀) ∈
      (v.item.task.runStamped v.frame v.item.inside v.live v.exact x).requests f)

include ok seen in
theorem replay :
    let hb := (v.item.task.stamped_gate v.frame v.item.inside v.live v.exact x f ok b₀ a₀ seen).1
    history v b₀ a₀ ha h go main r a fee budget one start =
      stamped v b₀ a₀ ha h go main r a fee budget one hb (start hb) :=
  history_eq v b₀ a₀ ha h go main r a fee budget one start _

end GI.LogSquared.Wide.Stages
end
