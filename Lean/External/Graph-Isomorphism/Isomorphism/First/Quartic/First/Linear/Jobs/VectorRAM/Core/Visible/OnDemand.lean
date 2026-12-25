module

public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Core.Visible.Descent
public import GIMachine.First.Atom.Strip.Iterate

@[expose] public section

/-!
# Recovering the cursor at each return using a bounded replay
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.FiniteAlgebra.Transport GI.Tables GI.Service

open GI.Vector.Homogeneous.Split.Atoms GI.RadicalFree Subgroup

namespace Socle

variable {α β : Type} {Γ : Context α} {p : α → Problem} {c : ∀ i, Cursor (p i)}

namespace Input

variable (h : Input Γ p) (hl : PermList Γ (fun i => (c i).l.map (p i).v.act))

include h

theorem square : Num Γ (fun i => Fintype.card (p i).v.X ^ 2) := by
  have hn := h.degree.congr fun i => (p i).v.size.symm
  exact (hn.mul hn).congr fun _ => (pow_two _).symm

theorem count : Num Γ (fun i => (p i).count) := h.square.add (Num.const Γ 1)

theorem current {n : α → ℕ} (hn : Num Γ n) :
    PermList Γ (fun i => ((p i).state (n i)).l.map (p i).v.act) := by
  let w := fun i j => (Codec.permutation (p i).v.n).list.put
    (((p i).state j).l.map (p i).v.act)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => w z.1 z.2)
  have k : Input Δ (fun z => p z.1) := h.pull Prod.fst some (fun _ _ => rfl)
  have step : Word Δ (fun z => w z.1 (z.2 + 1)) := by
    have old : Word Δ (fun z => w z.1 z.2) := Word.input Δ none
    have now := @forward _ _ (α × ℕ) Δ (fun z => p z.1) (fun z => (p z.1).state z.2) k old
    simp only [w,Problem.succ]
    exact now
  have hs : Num Γ (fun i => (p i).s.length) :=
    h.roots.count.congr fun _ => List.length_map _
  have cap := Atom.Probe.space_num h.degree (hs.add h.square)
  have init : Word Γ (fun i => w i 0) := h.roots
  suffices hs : Word Γ (fun i => w i (n i)) from hs
  refine Word.iterate (v := w) init hn step cap ?_
  intro i j _
  apply Atom.Probe.list_size
  rw [List.length_map]
  exact ((p i).state j).short

theorem back {n : α → ℕ} (hn : Num Γ n) (lt : ∀ i, n i < (p i).count)
    (old : PermList Γ (fun i => ((p i).returning (n i)).map (p i).v.act)) :
    PermList Γ (fun i => ((p i).returning (n i+1)).map (p i).v.act) := by
  let z := fun i => (p i).state ((p i).count - (n i+1))
  apply h.backward (c := z) (h.current (h.count.sub (hn.add (Num.const Γ 1))))
  apply Word.congr old
  intro i
  dsimp only [Problem.returning,z]
  rw [← (p i).succ,show (p i).count - (n i+1) + 1 = (p i).count - n i from by
    have := lt i
    omega]

theorem result : PermList Γ (fun i => ((p i).returning (p i).count).map (p i).v.act) := by
  let n := fun i => (p i).count
  let w := fun i j => (Codec.permutation (p i).v.n).list.put
    (((p i).returning j).map (p i).v.act)
  have init : Word Γ (fun i => w i 0) := by
    apply Word.congr (PermList.empty (Γ := Γ) (fun i => (p i).v.n))
    intro i
    simp only [w,Problem.start,List.map_nil]
  let Δ := (Γ.bindFin n).adjoin (fun z => w z.1 z.2.val)
  have k : Input Δ (fun z => p z.1) :=
    h.pull Sigma.fst (fun j => some (some j)) (fun _ _ => rfl)
  have j : Num Δ (fun z => z.2.val) := (Num.finIndex Γ n).pull id some (fun _ _ => rfl)
  have step := k.back j (fun z => z.2.isLt) (Word.input Δ none)
  refine Word.iterateFin (v := w) init h.count step
    (Atom.Probe.space_num h.degree h.square) ?_
  intro i m _
  apply Atom.Probe.list_size
  rw [List.length_map]
  exact Cursor.short_output _

abbrev rows (p : Problem) :=
  preRows p.v.D p.π p.onto p.s p.full p.t p.ker p.free p.bounded

theorem prepare : PermList Γ (fun i => (rows (p i)).map (p i).v.act) := by
  apply Word.congr (h.result.append h.ker)
  intro i
  simp only [rows,preRows,Problem.final,List.map_append]

theorem lifted : PermList Γ (fun i => (liftedRows (p i).v.D (p i).π (p i).onto
    (p i).s (p i).full (p i).t (p i).ker (p i).free (p i).bounded).map (p i).v.act) := by
  apply Word.congr (h.roots.normal (h.prepare.commutators h.prepare h.degree) h.degree)
  intro i
  let v := (p i).v
  have e := Image.normal_map v.D.ρ v.D.faithful v.D.points v.D.covers v.act v.faithful v.size
    (p i).s (NormalList.commutators (rows (p i)) (rows (p i)))
  rw [Atom.Grow.commutators_map] at e
  exact congrArg (Codec.permutation v.n).list.put e.symm

end Input

end Socle

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
