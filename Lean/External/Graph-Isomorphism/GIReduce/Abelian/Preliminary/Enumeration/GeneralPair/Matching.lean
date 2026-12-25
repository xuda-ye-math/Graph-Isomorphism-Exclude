module

public import GIReduce.Abelian.Preliminary.Quartic.Match.Visible.Width
public import GIReduce.Abelian.Preliminary.Quartic.Match.Order
public import GIReduce.Abelian.Preliminary.Quartic.GeneralPair.Display
public import GIReduce.Abelian.Preliminary.Enumeration.GeneralPair.Route

@[expose] public section

/-!
# A full comparison for a selected chart

The represented kernel determines the joint quotient. The matched
coset is saturated in the old chart. Both input subgroups may impose
arbitrary correlations among the original local rows.
-/

noncomputable section

namespace GI.Abelian.Preliminary.GeneralPair

open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
  GI.Faithful.Ordinary.Frame.Enumeration Match

universe v z

variable {H G Q I : Type} [Group H] [Group G] [Group Q] [DecidableEq H] [DecidableEq I]
    [Fintype I] {K : I → Type} [∀ i, Group (K i)] [∀ i, Finite (K i)]
    {π : G →* Q} {e : π.ker ≃* (∀ i, K i)} {d s b n : ℕ}
    {j : Internal d} {R : Frame j} {t : Raised.Plan}
    {B : Branch.{v,z,0}} {x : B.Node}
    (C : Cover.Chart H Q I n) (z : Test H) (q : H →* G) (gate : Prop)
    (go : B.Calls (fun y : R.Request t.rules => y.val.Reply) x)
    (hc : C.Valid q π e)
    (m : Moves π e) (hp : Function.Surjective π)
    (uniform : ∀ i j, Nonempty (K i ≃* K j)) (nontrivial : ∀ i, Nontrivial (K i))
    (hg : GammaHat d G) (U : Numbered d s Q)
    (ord : Simple.ExceptionalOrder.{0} d t.a)
    (hd : 5 ≤ d) (hlarge : 126 ≤ t.a)
    (allotted : Raised.Late.Available t (lateTable t) j) (budget : Mixed.Budget t b)
    (T : Tables.Reduction t.rates d) (ht : T.Correct) (tp : T.Priced)
    {v : I → ℕ} (adm : ∀ i, Admissible (K i) (v i))
    (hs : s ≤ (OrbitSolver.domain t).eval (Scales.mk d).P j.measure)
    (hm : total v ≤ 2 * R.maxLog)
    (hQ : Nat.clog 2 (Nat.card Q) ≤ R.topLog + CurrentTop.parameter d j.measure ^ t.depth)
    (selected : C.selected = true)
    (normalized : gate → (side q z.left).map π = (side q z.right).map π ∧
      z.left.rep = 1 ∧ π (q z.right.rep) = 1)

def enumerationMatching : Branch.Fragment go (Tables.Answer H)
      (fun a => gate → (Cover.question (C.computed.action C) z.left z.right).Correct a)
      True 0 0 (work t j / 6) (calls t j / 6) := by
  let δ := (hc.selected_iff.mp selected).choose
  let E := (hc.accepted selected uniform).choose
  letI : ∀ i, (E i).Characteristic := (hc.accepted selected uniform).choose_spec.choose
  have accepted : ∀ i, Heavy.Accept (E i) := (hc.accepted selected uniform).choose_spec.choose_spec
  letI := m.accepted accepted
  let rows : Match.Common π e (K δ) := ⟨m,fun i => (uniform i δ).some,nontrivial δ⟩
  let D := hc.motion accepted rows (hc.mark_le accepted) C.rowNumber hp
  exact enumerationRoute C z q gate go hc D accepted hg U hd hlarge allotted budget T ht tp hs hm
    (hc.markWidth_total accepted hg ord δ adm uniform) hQ normalized

end GI.Abelian.Preliminary.GeneralPair
