module

public import GIReduce.Abelian.Preliminary.Quartic.GeneralPair.Panel
public import GIReduce.Abelian.Preliminary.Quartic.Match.Source
public import GIReduce.Abelian.Preliminary.Quartic.Match.Dispatch
public import GIReduce.Vector.Homogeneous.Quartic.Enlarged.Aggregate
public import GIReduce.Bound.Enumeration.Ordinary.Enlarged

@[expose] public section

/-!
# Matching two correlated input cosets

The single row compares both full joint images. The common-top check
also defines a bounded rejection branch on arbitrary invalid replies.
The normalized gate is used only to prove correctness.
-/

noncomputable section

namespace GI.Abelian.Preliminary.GeneralPair

open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
  GI.Faithful.Ordinary.Frame.Enumeration Match

open GI.FiniteAlgebra.Transport

universe v z

variable {H G Q I : Type} [Group H] [Group G] [Group Q] [DecidableEq H] [DecidableEq I]
    [Fintype I] {K : I → Type} [∀ i, Group (K i)] [∀ i, Finite (K i)]
    {π : G →* Q} {e : π.ker ≃* (∀ i, K i)} {d s b n : ℕ}
    {j : Internal d} {R : Frame j} {t : Raised.Plan}
    {B : Branch.{v,z,0}} {x : B.Node}
    (C : Cover.Chart H Q I n) (z : Test H) (q : H →* G) (gate : Prop)
    (go : B.Calls (fun y : R.Request t.rules => y.val.Reply) x)
    (hc : C.Valid q π e)
    {E : ∀ i, Subgroup (K i)} [∀ i, (E i).Normal] [(product π e E).Normal]
    {k w m : ℕ} {u : I ≃ Fin k} (D : Motion π e E u w)
    (ha : ∀ i, Heavy.Accept (E i))
    (hg : GammaHat d G) (U : Numbered d s Q)
    (hd : 5 ≤ d) (hlarge : 126 ≤ t.a)
    (allotted : Raised.Late.Available t (lateTable t) j) (budget : Mixed.Budget t b)
    (T : Tables.Reduction t.rates d) (ht : T.Correct) (hp : T.Priced)
    (hs : s ≤ (OrbitSolver.domain t).eval (Scales.mk d).P j.measure)
    (hm : m ≤ 2 * R.maxLog) (hw : 2 * (k*w) ≤ m * (Scales.mk d).P ^ (33+t.a))
    (hQ : Nat.clog 2 (Nat.card Q) ≤ R.topLog + CurrentTop.parameter d j.measure ^ t.depth)
    (normalized : gate → (side q z.left).map π = (side q z.right).map π ∧
      z.left.rep = 1 ∧ π (q z.right.rep) = 1)

def enumerationRoute : Branch.Fragment go (Tables.Answer H)
      (fun a => gate → (Cover.question (C.computed.action C) z.left z.right).Correct a)
      True 0 0 (work t j / 6) (calls t j / 6) := by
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
    have price := P.aggregate_enumeration_priced A L N V hd hlarge budget allotted hs hm hw hX
    refine Match.dispatch go (P.paired A L N V) price.1 T 1 (D.marks (q z.right.rep))⁻¹
      hd ht hp price.2.1 price.2.2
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
  refine Branch.Fragment.terminal go (.done none) ?_ (fun _ _ => Nat.zero_le _)
    (fun _ _ => Nat.zero_le _)
  intro _ _ _ hg
  exact False.elim (h ((common_iff U q z.left z.right π).mpr (normalized hg).1))

end GI.Abelian.Preliminary.GeneralPair
