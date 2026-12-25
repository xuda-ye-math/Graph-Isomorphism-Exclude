module

public import Isomorphism.SingleExponential.Auxiliary.Rectangle.Job
public import Isomorphism.SingleExponential.Auxiliary.Components.Next
public import Isomorphism.SingleExponential.Auxiliary.Double.Arrive
public import Isomorphism.SingleExponential.Auxiliary.Replay.Rebase
public import Isomorphism.SingleExponential.Auxiliary.Replay.Delegate

@[expose] public section

/-!
# A translated orbit entry delegates to one ordinary comparison

The normalized subgroup acts on exactly the old letters. Algebra
coefficients are replaced by their effective actions. This preserves
the solution set without increasing the auxiliary storage parameter.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Pending

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Forest
open Adaptive

variable (p : Pending) (f : p.Frame) (d : Displayed f)

include d in
theorem series : Series (p.next f).G := by
  let : Finite p.delayed.G := p.delayed.D.finite
  change Series f.K
  cases d with
  | trivial ht => exact Series.trivial _
  | product _ _ a _ _ _ _ => exact a.series.transport (actionEquiv f).symm

def ordinary (p : Pending) (f : p.Frame) (d : Displayed f) := (p.next f).job (p.series f d)

theorem goal (g : f.K) :
    g ∈ (p.ordinary f d).charged.T ↔ g.val * f.z ∈ p.delayed.T :=
  Set.ext_iff.mp (((p.next f).job_solutions (p.series f d)).trans (p.next_goal f)) g

theorem smaller : (p.ordinary f d).charged.M < p.delayed.M :=
  entries.drop (p := p) (j := p.ordinary f d) ((p.next f).job_dimension _).le

theorem env_eq : (p.ordinary f d).env = entries.env p :=
  (p.next f).job_env _

abbrev frame := Relay.localFrame f (p.ordinary f d).charged.T
  (p.ordinary f d).charged.ht (p.ordinary f d).charged.M (p.ordinary f d).charged.hM

abbrev child := entries.ordinary (p.ordinary f d) (p.frame f d)

def parts : entries.normal (p.child f d) :=
  Relay.display f _ _ _ _ d

theorem inherits : f.size.Inherited (p.child f d).size :=
  Frame.inherited f.K _ _ _ _ f le_rfl f.localList f.local_top

def recover (r : (p.child f d).Restriction) : f.Restriction :=
  f.relay (p.goal f d) r

variable {c : ℕ}

def delegate : (entries.movement p f).Instruction entries.normal c :=
  .smaller (p.child f d) (p.parts f d) (p.inherits f d) (p.smaller f d) (p.recover f d)

section Transmission

variable {α : Type} {Γ : Context α} {steps : entries.Steps c}
    (q : α → Pending) (x : ∀ i, (q i).Frame) (a : ∀ i, Displayed (x i))

abbrev node := entries.movement p f

theorem visible (v : Visible (entries.encoding steps) Γ (fun i => (q i).node (x i)))
    (u : Double.Read Γ (fun i => (q i).ordinary (x i) (a i))) :
    Visible (entries.encoding steps) Γ (fun i => (q i).child (x i) (a i)) := by
  exact entries.arrive steps (fun i => (q i).ordinary (x i) (a i))
    (fun i => (q i).frame (x i) (a i)) u v.degree v.budget v.forest
    (fun _ => rfl) (fun _ => rfl)

theorem handles (v : Visible (entries.encoding steps) Γ (fun i => (q i).node (x i)))
    (masks : Word Γ (fun i => DomainWire.encode (a i)))
    (u : Double.Read Γ (fun i => (q i).ordinary (x i) (a i))) :
    HandlesInstruction (entries.encoding steps) Γ (fun i => (q i).node (x i))
      (fun i => (q i).delegate (x i) (a i)) := by
  have childView := visible q x a v u
  apply HandlesInstruction.smaller (entries.encoding steps) (fun i => (q i).node (x i))
    (fun i => (q i).child (x i) (a i)) (fun i => (q i).parts (x i) (a i))
    (fun i => (q i).inherits (x i) (a i)) (fun i => (q i).smaller (x i) (a i))
    (fun i => (q i).recover (x i) (a i))
  · exact childView.restrict _ (masks.congr (fun i =>
      (Relay.masks (x i) _ _ _ _ (a i)).symm))
  intro β e raw
  let y := fun i => (q (e i)).child (x (e i)) (a (e i))
  let r := fun i => (entries.contract steps).ruling (y i)
    ((q (e i)).parts (x (e i)) (a (e i)))
  let j := fun i => (q (e i)).ordinary (x (e i)) (a (e i))
  have z := Relay.restore (p := fun i => (q (e i)).delayed) (fun i => x (e i))
    (S := fun i => (j i).charged.T) (hS := fun i => (j i).charged.ht)
    (m := fun i => (j i).charged.M) (hm := fun i => (j i).charged.hM)
    (fun i => (q (e i)).goal _ (a (e i))) r
    (v.degree.reindex e) (v.coset.reindex e)
    (raw.congr (fun i => Relay.verdict_eq (y i) (r i)))
  exact z.congr (fun i => (Relay.verdict_eq ((q (e i)).node (x (e i)))
    ((q (e i)).recover _ (a (e i)) (r i))).symm)

end Transmission

end GI.RAM.Auxiliary.SingleExponential.Components.Pending
