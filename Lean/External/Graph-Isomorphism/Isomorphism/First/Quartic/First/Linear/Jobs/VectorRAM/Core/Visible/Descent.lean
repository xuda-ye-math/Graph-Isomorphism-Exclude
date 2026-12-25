module

public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Core.Visible.Selector

@[expose] public section

/-!
# The forward and backward passes of the minimal factor search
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

include hl

theorem advance (a : ∀ i, ¬ (c i).closed) :
    PermList Γ (fun i => (c i).step.l.map (p i).v.act) := by
  have res := VectorRAM.Radical.centralizes (fun i => (p i).v) (fun i => (p i).L)
    (fun i => (p i).π) (fun i => (p i).onto) (fun i => (p i).d)
    (fun i => (p i).s) (fun i => (p i).full) (fun i => (p i).t) (fun i => (p i).ker)
    (fun i => (c i).seed (a i)) (fun i => ((c i).atom (a i)).property)
    (fun i => (c i).perfect (a i)) (fun i => (p i).bounded.subgroup _)
    (fun i => (c i).l) h.degree h.param h.scale h.five h.roots h.ker (h.chosen (c := c) hl a) hl
  apply Word.congr res
  intro i
  dsimp only
  rw [Cursor.step,dite_eq_right (a i)]
  rfl

theorem forward : PermList Γ (fun i => (c i).step.l.map (p i).v.act) := by
  let P := fun i => (c i).closed
  apply Image.cases_word (h.closed (c := c) hl)
  · let e := @Subtype.val α P
    apply Word.congr (hl.reindex e)
    intro j
    dsimp only
    rw [Cursor.step,dite_eq_left j.property]
  let e := @Subtype.val α (fun i => ¬ P i)
  exact (h.reindex e).advance (c := fun j => c (e j)) (hl.reindex e) Subtype.property

variable (old : PermList Γ (fun i => (c i).step.output.map (p i).v.act))

include old

theorem restore (a : ∀ i, ¬ (c i).closed) :
    PermList Γ (fun i => (c i).output.map (p i).v.act) := by
  have one := (PermList.empty (fun i => (p i).v.n)).cons (h.chosen (c := c) hl a)
  have joined := (h.roots.normal one h.degree).append old
  apply Word.congr (joined.compressed h.degree)
  intro i
  let v := (p i).v
  dsimp only
  rw [(c i).return_step (a i),v.reduce,List.map_append,Domain.normal,
    Image.normal_map _ v.D.faithful _ v.D.covers v.act v.faithful v.size,
    List.map_cons,List.map_nil]

theorem backward : PermList Γ (fun i => (c i).output.map (p i).v.act) := by
  let P := fun i => (c i).closed
  apply Image.cases_word (h.closed (c := c) hl)
  · let e := @Subtype.val α P
    apply Word.congr (PermList.empty (Γ := Γ.reindex e) (fun j => (p (e j)).v.n))
    intro j
    dsimp only
    rw [(c j.val).empty j.property,List.map_nil]
  let e := @Subtype.val α (fun i => ¬ P i)
  exact (h.reindex e).restore (c := fun j => c (e j))
    (hl.reindex e) (old.reindex e) Subtype.property

end Input

end Socle

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
