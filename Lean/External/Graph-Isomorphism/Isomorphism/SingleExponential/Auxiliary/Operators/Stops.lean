module

public import Isomorphism.SingleExponential.Auxiliary.Operators.DomainMask
public import Isomorphism.First.Enumeration.Mixed.Selection.Lists

@[expose] public section

/-!
# Computing the balanced masks from the ordered domains

The starting and stopping indices are displayed numbers. Each width
is the population of a displayed bitmap on the original letters.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.AnchorRAM

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open First.Quartic.Inflation Affine.Mixed First.Quartic.LabelScheme
open GI.Auxiliary.SingleExponential GI.Auxiliary.SingleExponential.Operators
open GI.FiniteAlgebra GI.Position.Batches Module BasisRAM MulOpposite
open Recursion Adaptive TreeWire GI.Position.Equalizer

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {q : α → Instance} {f : ∀ i, Frame Forest.history (q i)}
    {k : α → ℕ} {d : ∀ i, Forest.Display (f i) (Fin (k i))}
    {r : ∀ i, Finset (Fin (k i))}

variable (hs : Num Γ (fun i => (q i).degree)) (a : DomainWire.Listed Γ d)
    (j : ∀ i, Fin (k i)) (hj : Num Γ (fun i => (j i).val))
    (small : ∀ i l, 12 * (d i).parts.n l ≤ (q i).degree)
include hs a hj

theorem stops : Num Γ (fun i => (d i).parts.stop (j i) (small i)) := by
  let m := fun i => k i + 1
  let t := fun i => (⟨(d i).parts.stop (j i) (small i),
    Nat.lt_succ_of_le ((d i).parts.stop_le (j i) (small i))⟩ : Fin (m i))
  have hk := DomainWire.Listed.count a
  refine firstFin (n := m) (p := fun i l => (q i).degree ≤
    3 * (d i).parts.width (Parts.before (j i) l.val)) (hk.add (Num.const _ 1)) ?_ t
    (fun i => (d i).parts.stop_spec (j i) (small i))
    (fun i _ hl => Nat.find_min (show ∃ r, (q i).degree ≤
      3 * (d i).parts.width (Parts.before (j i) r) from
      ⟨k i,(d i).parts.reaches (j i) (small i)⟩) hl)
  have u := Double.Site.initial_segment (hk.liftFin m)
    (fun z => j z.1) (hj.liftFin m) (Num.finIndex Γ m)
  have v := union (d := fun z : Σ i, Fin (m i) => d z.1)
    (hs.liftFin m) (Word.liftFin a m) u
  have w := (Cover.Shown.card v).congr fun _ => Forest.Display.domain_size _ _
  exact Selector.leBit (hs.liftFin m) ((Num.const _ 3).mul w)

theorem balancedMask (rev : Bool) :
    SetWord Γ (fun i => Narrow.mask (d i).parts (small i) rev (j i)) := by
  have hk := DomainWire.Listed.count a
  have inner := Double.Site.initial_segment hk j hj (stops hs a j hj small)
  cases rev
  · have inside := (inner.liftFin k).mem Sigma.snd (Num.finIndex Γ k)
    have eq := bit_eq_num (Num.finIndex Γ k) (hj.liftFin k)
    apply SetWord.make hk
    apply (bit_not (bit_and (bit_not eq) (bit_not inside))).congr
    intro z
    rw [Narrow.mask,ite_eq_right Bool.false_ne_true,Parts.outer,Parts.inner,
      Finset.mem_insert,Fin.val_inj,← not_or,not_not]
  exact Double.Site.complement hk inner

theorem omittedMask (rev : Bool) :
    Domain Γ d (fun i => (Narrow.mask (d i).parts (small i) rev (j i))ᶜ) :=
  union hs a (Double.Site.complement (DomainWire.Listed.count a) (balancedMask hs a j hj small rev))

end GI.RAM.Auxiliary.SingleExponential.AnchorRAM
