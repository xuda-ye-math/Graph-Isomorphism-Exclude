module

public import GIReduce.LogSquared.Positions.OrderReply
public import GIMachine.First.Atom.Probe.Trials
public import GIMachine.First.Atom.Pointwise.Fast
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Reply

@[expose] public section

/-! # Read the first attainable image and its actual coset representative -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

namespace Presentation
open Atom GI.Service.Domain.Ordered
variable (v : α → View) (s : ∀ a, List (v a).G) (x : ∀ a, (v a).X)
    (u : ∀ a, (v a).G)

theorem search (y : ∀ a, (v a).X) (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (hx : Num Γ (fun a => ((v a).e (x a)).val))
    (hu : Scan.Table Γ (fun a => (v a).act (u a)))
    (hy : Num Γ (fun a => ((v a).e (y a)).val)) :
    PermList Γ (fun a => (hit (v a).D (s a) (x a) (u a) (y a)).toList.map (v a).act) := by
  let r := fun a => Sift.orbitReps (v a).D.ρ (x a) (s a)
  have h := Probe.translate v r u hn (Probe.orbit v s x hn hs hx) hu
  exact Probe.hit v (fun a => (r a).map (· * u a)) x y hn h hx hy

theorem present (z : ∀ a, Option (v a).G)
    (h : PermList Γ (fun a => (z a).toList.map (v a).act)) :
    Num Γ (fun a => bit ((z a).isSome = true)) := by
  apply h.count.congr
  intro a
  cases z a with
  | none => exact (bit_false (by decide : (none : Option Unit).isSome ≠ true)).symm
  | some => exact (bit_true rfl).symm

theorem first (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (hx : Num Γ (fun a => ((v a).e (x a)).val))
    (hu : Scan.Table Γ (fun a => (v a).act (u a))) :
    Num Γ (fun a => ((v a).e (target (v a).D (s a) (x a) (u a))).val) := by
  let l := fun a => (v a).D.points
  let k := fun a => (l a).length
  let w := fun z : Σ a, Fin (k a) => v z.1
  have hy := Pointwise.get_num w (fun z => l z.1) Sigma.snd
    ((Pointwise.all_points v hn).liftFin k) (Num.finIndex Γ k)
  have hp := search w (fun z => s z.1) (fun z => x z.1) (fun z => u z.1)
    (fun z => (l z.1).get z.2) (hn.liftFin k) (hs.liftFin k) (hx.liftFin k) (hu.liftFin k) hy
  obtain ⟨i,hi,e⟩ := find_some (l := l)
    (q := fun a y => (hit (v a).D (s a) (x a) (u a) y).isSome)
    (Probe.points_length v hn) (present w _ hp)
    (fun a => target_found (v a).D (s a) (x a) (u a))
  exact (Pointwise.get_num v l i (Pointwise.all_points v hn) hi).congr fun a => by rw [e]

theorem next (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (hx : Num Γ (fun a => ((v a).e (x a)).val))
    (hu : Scan.Table Γ (fun a => (v a).act (u a))) :
    Scan.Table Γ (fun a => (v a).act (step (v a).D (s a) (x a) (u a))) :=
  Probe.defaultOne v _ hn (search v s x u _ hn hs hx hu (first v s x u hn hs hx hu))

end Presentation

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
