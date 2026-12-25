module

public import GIReduce.Abelian.Preliminary.Quartic.Match.Visible.Slots
public import GIReduce.Abelian.Preliminary.Quartic.Match.Order
public import GIReduce.Abelian.Preliminary.Enumeration.Match.Route
public import GIReduce.Abelian.Types.Ordinary.Quartic.Assemble

@[expose] public section

/-!
# The first step for a direct preliminary controller

The representation of the selected ambient rows is fixed before
any reply is inspected. The matching query uses the same table
reduction and the same late price as the surrounding ordinary frame.
-/

noncomputable section

namespace GI.Abelian.Preliminary.Cover.Chart

open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
  GI.Faithful.Ordinary.Frame.Enumeration

universe v z

variable {H G Q I : Type} [Group H] [Group G] [Group Q] [DecidableEq H] [DecidableEq I]
    [Fintype I] {K : I → Type} [∀ i, Group (K i)] [∀ i, Finite (K i)]
    {π : G →* Q} {e : π.ker ≃* (∀ i, K i)}
    {n d s b : ℕ} {j l : Internal d} {R : Frame j} {F : Frame l} {t : Raised.Plan}
    {B : Branch.{v,z,0}} {x : B.Node}
    (C : Chart H Q I n) (r : Request H) (M : Lifts C.top r.left)
    (q : H →* G) (gate : Prop) (go : B.Calls (fun y : R.Request t.rules => y.val.Reply) x)
    (hc : C.Valid q π e) (m : Moves π e) (hp : Function.Surjective π)
    (uniform : ∀ i j, Nonempty (K i ≃* K j)) (nontrivial : ∀ i, Nontrivial (K i))
    (hg : GammaHat d G) (U : Numbered d s Q) (ord : Simple.ExceptionalOrder.{0} d t.a)
    (hd : 5 ≤ d) (ha : 126 ≤ t.a) (scope : R.Raised F (OrbitSolver.domain t) t.depth)
    (allotted : Raised.Late.Available t (lateTable t) j) (budget : Mixed.Budget t b)
    (T : Tables.Reduction t.rates d) (ht : T.Correct) (tp : T.Priced)
    (hs : s ≤ l.measure) (hk : Fintype.card I ≤ l.measure^(13*12))
    (hw : ∀ i, Nat.clog 2 (Nat.card (K i)) ≤ F.maxLog)
    (htop : Nat.clog 2 (Nat.card Q) ≤ F.topLog)
    (normalized : gate → r.Normalized q π e)

def enumerationMatchingStep : C.FirstStep q gate go (work t j) (calls t j) (C.firstTest r M) := by
  intro selected
  let δ := (hc.selected_iff.mp selected).choose
  let E := (hc.accepted selected uniform).choose
  letI : ∀ i, (E i).Characteristic := (hc.accepted selected uniform).choose_spec.choose
  have accepted : ∀ i, Heavy.Accept (E i) := (hc.accepted selected uniform).choose_spec.choose_spec
  letI := m.accepted accepted
  let rows : Match.Common π e (K δ) := ⟨m,fun i => (uniform i δ).some,nontrivial δ⟩
  let D := hc.motion accepted rows (hc.mark_le accepted) C.rowNumber hp
  exact D.enumerationRoute C r M q gate go hc m accepted hg U hd ha scope allotted budget T ht tp hs hk
    (hc.markWidth_log accepted hg ord hw) htop normalized

end GI.Abelian.Preliminary.Cover.Chart
