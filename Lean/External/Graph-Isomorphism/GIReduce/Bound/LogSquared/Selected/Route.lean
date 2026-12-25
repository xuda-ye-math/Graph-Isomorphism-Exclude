module

public import GIReduce.Bound.LogSquared.Selected.Capacity
public import GIReduce.Abelian.Preliminary.Quartic.Match.Source

@[expose] public section

/-!
# Selected matching on a short motion at the original degree parameter
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Selected
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
  GI.Faithful.Ordinary.Frame
open Focused
universe v z

open GI.Abelian GI.Abelian.Preliminary GI.Abelian.Preliminary.Match
open GI.Abelian.Preliminary.Match.Motion GI.FiniteAlgebra.Transport Track

variable {H G Q I : Type} [Group H] [Group G] [Group Q] [DecidableEq H] [DecidableEq I]
    [Fintype I] {K : I → Type} [∀ i, Group (K i)] [∀ i, Finite (K i)]
    {π : G →* Q} {e : π.ker ≃* (∀ i, K i)} {E : ∀ i, Subgroup (K i)}
    [∀ i, (E i).Normal] [(product π e E).Normal]
    {k w n d s b : ℕ} {u : I ≃ Fin k} (D : Motion π e E u w)
    {j : Internal d} {R : Frame j} {c : Rules} {l t A work calls : ℕ} {Y : Mixed.State}
    {B : Branch.{v,z,0}} {x : B.Node}
    (C : Cover.Chart H Q I n) (r : Request H) (M : Lifts C.top r.left)
    (q : H →* G) (gate : Prop) (go : B.Calls (reply (F := R) (c := c) (w := l) (u := t)) x)
    (hc : C.Valid q π e) (m : Moves π e) (ha : ∀ i, Heavy.Accept (E i))
    (hg : GammaHat d G) (U : Numbered d s Q)
    (main : GI.CFSG) (path : Reaches R b Y)
    (P₀ : Early.Space R c l t A b) (T : TablesAt R c l t A work calls) (fee : ℕ)
    (hs : s ≤ Y.topDomain) (hk : k ≤ Y.mass) (hp : 2*(k*w) ≤ Y.mass * Boards.span d)
    (hw : w ≤ Early.letters R) (hQ : Nat.clog 2 (Nat.card Q) ≤ Y.topLog)
    (normalized : gate → r.Normalized q π e)

def route :
    Fragment go (Tables.Answer H) (C.gated q gate (.matching (C.firstTest r M)))
      True 0 0 (cost (Early.degree j b) fee work)
      (Route.count (Early.degree j b) (Early.degree j b) calls) := by
  let S := C.matchedInput r M
  let X := (side q r.second).map π
  have hT : (side q r.second).map π = X := rfl
  by_cases h : common U q S r.second π = true
  · have hS : (side q S).map π = X := (common_iff U q S r.second π).mp h
    let P := D.panel hS
    let A := D.panel hT
    let L := D.numbered U q S hg
    let N := D.numbered U q r.second hg
    let V := numberedTop U q r.second π
    let := Finite.of_injective U.action U.injective
    have hX := (Nat.clog_mono_right 2 X.card_le_card_group).trans hQ
    have bound := Selected.panel main path P A L N V hs hk hp
    have rows := P.heavy_rows A L N V (row_size u w)
    refine dispatch go T (capacity main path P₀ hX) P₀.packets
      (P.paired A L N V) bound (P.numbering A L N V).classBound
      (fun i => (rows i).trans hw) 1 (D.marks (q r.second.rep))⁻¹ fee
      (C.gated q gate (.matching (C.firstTest r M)))
      (fun a => C.packed (D.recover (C.computed.action C) S r.second C.view U q hS hT a)) ?_ ?_
    · intro reject hg
      have hl : P.Complete :=
        D.complete hS (D.masked hc r M m ha) (isolate_first _ m ha)
      have hr : A.Complete :=
        D.complete hT rfl (isolate_second (normalized hg).independent)
      exact False.elim (reject (P.passes A L N V hl hr))
    intro a he hg
    change answers (C.packed _) = (C.firstTest r M).target
    rw [C.packed_exact]
    exact D.recover_exact _ S r.second C.view U q hS hT a
      (D.denominator hc ha) rfl (normalized hg).trivial he
  refine Fragment.terminal go (.charge fee (.done none)) ?_ (fun _ _ => by
    rw [Query.localCost,Query.localCost,add_zero]; exact Nat.le_add_left _ _)
    (fun _ _ => Nat.zero_le _)
  intro _ _ _ hg
  exact False.elim (h ((common_iff U q S r.second π).mpr
    (D.top hc r M m ha (normalized hg).common)))

end GI.LogSquared.Wide.Selected
end
