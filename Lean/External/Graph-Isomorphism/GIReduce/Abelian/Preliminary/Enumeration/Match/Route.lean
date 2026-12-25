module

public import GIReduce.Bound.Enumeration.Ordinary.Enlarged
public import GIReduce.Abelian.Preliminary.Quartic.Match.Source
public import GIReduce.Abelian.Preliminary.Quartic.Match.Dispatch
public import GIReduce.Abelian.Preliminary.Enumeration.Marks.Price.Options

@[expose] public section

/-!
# The matching stage on a selected chart

Two input sifts detect disagreement of the tops. For equal tops the
two actual images are numbered by their projected generators. The
complete panel test and all local costs apply on arbitrary replies.
The semantic gate is used only for the proof of the answer.
-/

noncomputable section

namespace GI.Abelian.Preliminary.Match.Motion

open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
  GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Enumeration
open GI.FiniteAlgebra.Transport

universe v z

variable {H G Q I : Type} [Group H] [Group G] [Group Q] [DecidableEq H] [DecidableEq I]
    [Fintype I] {K : I → Type} [∀ i, Group (K i)] [∀ i, Finite (K i)]
    {π : G →* Q} {e : π.ker ≃* (∀ i, K i)} {E : ∀ i, Subgroup (K i)}
    [∀ i, (E i).Normal] [(product π e E).Normal]
    {k w n d s b : ℕ} {u : I ≃ Fin k} (D : Motion π e E u w)
    {j l : Internal d} {R : Frame j} {F : Frame l} {t : Raised.Plan}
    {B : Branch.{v,z,0}} {x : B.Node}
    (C : Cover.Chart H Q I n) (r : Request H) (M : Lifts C.top r.left)
    (q : H →* G) (gate : Prop) (go : B.Calls (fun y : R.Request t.rules => y.val.Reply) x)
    (hc : C.Valid q π e) (m : Moves π e) (ha : ∀ i, Heavy.Accept (E i))
    (hg : GammaHat d G) (U : Numbered d s Q)
    (hd : 5 ≤ d) (hlarge : 126 ≤ t.a) (scope : R.Raised F (OrbitSolver.domain t) t.depth)
    (allotted : Raised.Late.Available t (lateTable t) j) (budget : Mixed.Budget t b)
    (T : Tables.Reduction t.rates d) (ht : T.Correct) (hp : T.Priced)
    (hs : s ≤ l.measure) (hk : k ≤ l.measure^(13*12))
    (hw : w ≤ (F.maxLog+1)*(Scales.mk d).P^(33+t.a))
    (hQ : Nat.clog 2 (Nat.card Q) ≤ F.topLog)
    (normalized : gate → r.Normalized q π e)

def enumerationRoute :
    Branch.Fragment go (Tables.Answer H) (C.gated q gate (.matching (C.firstTest r M)))
      True 0 0 (work t j / 3) (calls t j / 3) := by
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
    have price := P.heavy_priced_enumeration A L N V hd hlarge scope (paired allotted)
      hs hk hw hX (row_size u w)
    refine dispatch go (P.paired A L N V) price.1 T 1 (D.marks (q r.second.rep))⁻¹ hd ht hp
      (price.2.1.trans (stage_work hd budget j)) (price.2.2.trans (stage_calls budget j))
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
  refine Branch.Fragment.terminal go (.done none) ?_ (fun _ _ => Nat.zero_le _)
    (fun _ _ => Nat.zero_le _)
  intro _ _ _ hg
  exact False.elim (h ((common_iff U q S r.second π).mpr
    (D.top hc r M m ha (normalized hg).common)))

end GI.Abelian.Preliminary.Match.Motion
