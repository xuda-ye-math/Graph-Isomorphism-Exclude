module

public import Isomorphism.LogSquared.CircuitRAM.Compiler
public import GIMachine.First.Quartic.LabelScheme.Roster
public import GIMachine.First.Image.Locate

@[expose] public section

/-! # Fixed polynomial formulas for the three operand searches -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 4500

namespace GI.LogSquared.StraightLine

open GI.Sift
open scoped _root_.Classical

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Atom
open GI.Faithful (Perm)
namespace Wire

variable {α : Type} {Γ : Context α} {n : α → ℕ}
    {l : ∀ a, List (Perm (n a))} {x : ∀ a, Perm (n a)}
    (hn : Num Γ n) (hl : PermList Γ l) (hx : Scan.Table Γ x)

theorem least {d : α → ℕ} (p : ∀ a, Fin (d a) → Prop)
    (h : ∀ a, ∃ i, p a i) (hd : Num Γ d)
    (test : Num (Γ.bindFin d) (fun z => bit (p z.1 z.2))) :
    Num Γ (fun a => (minimum (p a) (h a)).val) :=
  firstFin (p := p) hd test _ (fun a => (minimum_spec (h a)).1)
    (fun a => (minimum_spec (h a)).2)

include hn hl hx

theorem gate (i j k : ∀ a, Fin (l a).length) (hi : Num Γ (fun a => (i a).val))
    (hj : Num Γ (fun a => (j a).val)) (hk : Num Γ (fun a => (k a).val)) :
    Num Γ (fun a => bit (matchesGate (l a) (x a) (i a) (j a) (k a))) := by
  have left := (hl.get hn (i := i) hi).mul (hl.get hn (i := j) hj) hn
  have v := left.mul ((hl.get hn (i := k) hk).inv hn) hn
  apply (bit_isZero (v.distance_num hx hn)).congr
  intro a
  exact congrArg bit (propext (Scan.distance_eq _ _))

theorem two (i j : ∀ a, Fin (l a).length) (hi : Num Γ (fun a => (i a).val))
    (hj : Num Γ (fun a => (j a).val)) :
    Num Γ (fun a => bit (∃ k, matchesGate (l a) (x a) (i a) (j a) k)) := by
  let d := fun a => (l a).length
  exact Quartic.LabelScheme.bit_exists (q := fun a => matchesGate (l a) (x a) (i a) (j a))
    hl.count (gate (hn.liftFin d) (hl.liftFin d) (hx.liftFin d)
      (fun z => i z.1) (fun z => j z.1) Sigma.snd (hi.liftFin d) (hj.liftFin d)
      (Num.finIndex Γ d))

theorem one (i : ∀ a, Fin (l a).length) (hi : Num Γ (fun a => (i a).val)) :
    Num Γ (fun a => bit (∃ j k, matchesGate (l a) (x a) (i a) j k)) := by
  let d := fun a => (l a).length
  exact Quartic.LabelScheme.bit_exists
    (q := fun a j => ∃ k, matchesGate (l a) (x a) (i a) j k) hl.count
    (two (hn.liftFin d) (hl.liftFin d) (hx.liftFin d)
      (fun z => i z.1) Sigma.snd (hi.liftFin d) (Num.finIndex Γ d))

end Wire

end GI.LogSquared.StraightLine
end
