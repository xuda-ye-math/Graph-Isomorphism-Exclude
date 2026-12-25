module

public import GIReduce.Abelian.Preliminary.Enumeration.GeneralPair.Reached
public import GIReduce.Abelian.Types.Ordinary.Quartic.Paid

@[expose] public section

/-!
# The selected matching stage allocates no recursive address

A failed common-top check, a failed linkage check and a successful
table submission all run local programs. The matching stage therefore
leaves every recursive visit to the following ordinary tests.
-/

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
    [Finite Q] {hd : 5 ≤ d} {k w : ℕ} {r : Rules} (S : Core t hd k)
    (budget : Bounds t b (lateTable t) r) (hlarge : 126 ≤ t.a)
    {v : I → ℕ} (adm : ∀ i, Admissible (K i) (v i))
    (reach : Mixed.Reached R b (state K v Q w n s))
    (hm : total v ≤ 2 * R.maxLog) (selected : C.selected = true)
    (normalized : gate → (side q z.left).map π = (side q z.right).map π ∧
      z.left.rep = 1 ∧ π (q z.right.rep) = 1)

theorem enumerationReached_visits (f : R.ShortAnswers t.rules) :
    (enumerationReached C z q gate go hc m hp uniform nontrivial hg U S budget hlarge
      adm reach hm selected normalized).visits f = [] := by
  simp only [enumerationReached,enumerationMatching,enumerationRoute]
  split
  · simp only [Match.dispatch]
    split <;> rfl
  rfl

theorem enumerationReached_pays (f : R.ShortAnswers t.rules) :
    (enumerationReached C z q gate go hc m hp uniform nontrivial hg U S budget hlarge
      adm reach hm selected normalized).Pays f := by
  intro y hy
  rw [enumerationReached_visits] at hy
  exact (List.not_mem_nil hy).elim

end GI.Abelian.Preliminary.GeneralPair
