module

public import GIReduce.Abelian.Preliminary.Quartic.GeneralPair.Panel
public import GIReduce.Bound.LogSquared.Synchronized.Aggregate

@[expose] public section

/-!
# Correlated left and right images on the full padded mark set
-/
noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Synchronized
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
  GI.Faithful.Ordinary.Frame
open GI.Abelian GI.Abelian.Preliminary GI.Abelian.Preliminary.Match
open GI.Abelian.Preliminary.Match.Motion GI.FiniteAlgebra.Transport Track Focused
universe v z
open GI.Abelian.Preliminary.GeneralPair
variable {H G Q I : Type} [Group H] [Group G] [Group Q] [DecidableEq H] [DecidableEq I]
    [Fintype I] {K : I → Type} [∀ i, Group (K i)] [∀ i, Finite (K i)]
    {π : G →* Q} {e : π.ker ≃* (∀ i, K i)} {E : ∀ i, Subgroup (K i)}
    [∀ i, (E i).Normal] [(product π e E).Normal]
    {k w n d s b : ℕ} {u : I ≃ Fin k} (D : Motion π e E u w)
    {j : Internal d} {R : Frame j} {c : Rules} {l t A work calls : ℕ} {Y : Mixed.State}
    {B : Branch.{v,z,0}} {x : B.Node}
    (C : Cover.Chart H Q I n) (z : Test H)
    (q : H →* G) (gate : Prop) (go : B.Calls (reply (F := R) (c := c) (w := l) (u := t)) x)
    (hc : C.Valid q π e) (ha : ∀ i, Heavy.Accept (E i))
    (hg : GammaHat d G) (U : Numbered d s Q)
    (main : GI.CFSG) (path : Reaches R b Y)
    (P₀ : Early.Space R c l t A b) (T : TablesAt R c l t A work calls) (fee : ℕ)
    (hs : s ≤ Y.topDomain) (hk : 1 ≤ Y.mass) (hp : 2*(k*w) ≤ Y.mass * Boards.span d)
    (hm : Y.mass ≤ 2*R.maxLog) (hQ : Nat.clog 2 (Nat.card Q) ≤ Y.topLog)
    (normalized : gate → (side q z.left).map π = (side q z.right).map π ∧
      z.left.rep = 1 ∧ π (q z.right.rep) = 1)

def route : Fragment go (Tables.Answer H)
    (fun a => gate → (Cover.question (C.computed.action C) z.left z.right).Correct a)
    True 0 0 (Selected.cost (Early.degree j b) fee work)
    (Route.count (Early.degree j b) (Early.degree j b) calls) := by
  let X := (side q z.right).map π
  have hT : (side q z.right).map π = X := rfl
  by_cases h : common U q z.left z.right π = true
  · have hS : (side q z.left).map π = X := (common_iff U q z.left z.right π).mp h
    let P := merge (D.panel hS)
    let A := merge (D.panel hT)
    let L := D.numbered U q z.left hg
    let N := D.numbered U q z.right hg
    let V := numberedTop U q z.right π
    let := Finite.of_injective U.action U.injective
    have hX := (Nat.clog_mono_right 2 X.card_le_card_group).trans hQ
    have bound := aggregate P A L N V main path hs hk hp rfl
    refine Selected.dispatch go T (Selected.capacity main path P₀ hX) P₀.packets
      (P.paired A L N V) bound (P.numbering A L N V).classBound
      (fun i => (fiber P A L N V i).trans (letter_bound hp hm)) 1 (D.marks (q z.right.rep))⁻¹ fee
      (fun a => gate → (Cover.question (C.computed.action C) z.left z.right).Correct a)
      (fun a => C.packed (D.recover (C.computed.action C) z.left z.right C.view U q hS hT a))
      ?_ ?_
    · exact fun reject => False.elim (reject (P.passes A L N V (complete _) (complete _)))
    intro a he hg
    change answers (C.packed _) = _
    rw [C.packed_exact]
    exact D.recover_exact _ z.left z.right C.view U q hS hT a
      (D.denominator hc ha) (normalized hg).2.1 (normalized hg).2.2
      (he.trans (equalizer (D.panel hS) (D.panel hT) _ (fun _ => rfl)))
  refine Fragment.terminal go (.charge fee (.done none)) ?_ (fun _ _ => by
    rw [Query.localCost,Query.localCost,add_zero]; exact Nat.le_add_left _ _)
    (fun _ _ => Nat.zero_le _)
  intro _ _ _ hg
  exact False.elim (h ((common_iff U q z.left z.right π).mpr (normalized hg).1))

end GI.LogSquared.Wide.Synchronized
end
