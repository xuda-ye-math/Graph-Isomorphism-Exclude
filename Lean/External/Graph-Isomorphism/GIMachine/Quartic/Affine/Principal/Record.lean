module

public import GIMachine.Quartic.Affine.Principal.Restriction
public import GIMachine.Quartic.Affine.Operators.Eval
public import GIMachine.Quartic.Elimination.Lift

@[expose] public section

/-!
# The record carried by a restriction chain

A child packet uses the original numbering restricted to the child
subgroup. Its zero cocycle is canonical. The projection is recorded
on the original spanning list, allowing direct access at every depth.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.Quartic GI.RAM.Quartic.Aligned.Common

section Code

variable {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (M : GI.Vector.Affine.Frame.{0,0,0} p P d)

def zeroJob : Job M where
  f _ := 0
  cocycle _ _ := by rw [map_zero,zero_add]
  target := 0

variable {M} (u : M.G →* Perm m) (r : M.Restriction)

def projection := Elimination.rows r.child.coords.tests (M.coords.gens.map r.project)

def record :=
  Driver.frame (projection r) ++ packet (u.comp r.embed) (zeroJob r.child)

end Code

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}

structure Recorded (Γ : Context α) (u : ∀ a, (M a).G →* Perm (m a))
    (r : ∀ a, (M a).Restriction) : Prop where
  child : Data Γ (M := fun a => (r a).child)
    (fun a => (u a).comp (r a).embed) (fun a => zeroJob (r a).child)
  project : Word Γ (fun a => projection (r a))

namespace Recorded

variable {r : ∀ a, (M a).Restriction}

theorem read (h : Word Γ (fun a => record (u a) (r a))) :
    Recorded Γ u r := by
  unfold record at h
  obtain ⟨hp,hc⟩ := Fields.split h
  exact ⟨Data.read hc,hp⟩

theorem write (h : Recorded Γ u r) : Word Γ (fun a => record (u a) (r a)) :=
  (Fields.frame_word h.project).append h.child.write

theorem pull (h : Recorded Γ u r) {β : Type} {Δ : Context β}
    (f : β → α) (k : Γ.Key → Δ.Key) (hf : ∀ i z, Δ.val (k i) z = Γ.val i (f z)) :
    Recorded Δ (M := fun z => M (f z))
      (fun z => u (f z)) (fun z => r (f z)) :=
  ⟨h.child.pull f k hf,h.project.pull f k hf⟩

theorem liftFin (h : Recorded Γ u r) (n : α → ℕ) :
    Recorded (Γ.bindFin n) (M := fun z => M z.1)
      (fun z => u z.1) (fun z => r z.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem zero (h : Data Γ u x) :
    Data Γ u (fun a => zeroJob (M a)) := by
  have z := Elimination.zero_row (fun a => (M a).coords.tests) h.width
  refine ⟨h.prime,h.degree,h.width,h.perms,h.basis,?_,h.actions,z⟩
  exact Elimination.map_rows (l := fun a => (M a).gens)
    (fun a => (zeroJob (M a)).f) h.count (z.liftFin _)

theorem start (h : Data Γ u x)
    (hs : ∀ a, (M a).action.Simple) (hn : ∀ a, 0 < (M a).dimension) :
    Recorded Γ u (fun a => Frame.Restriction.refl (M a) (hs a) (hn a)) := by
  refine ⟨zero h,?_⟩
  apply h.basis.congr
  intro a
  change _ = Elimination.rows (M a).coords.tests ((M a).coords.gens.map id)
  rw [List.map_id]

theorem eval (h : Data Γ u x) (hr : Recorded Γ u r)
    (v : ∀ a, (M a).V)
    (hv : Word Γ (fun a => Elimination.row (M a).coords.tests (v a))) :
    Word Γ (fun a => Elimination.row (r a).child.coords.tests ((r a).project (v a))) :=
  Operators.eval (fun a => (M a).coords) (fun a => (r a).child.coords.tests)
    (fun a => (r a).project) v h.prime h.width hr.child.width h.basis hr.project hv

set_option maxHeartbeats 550000 in
theorem comp (h : Data Γ u x) (hr : Recorded Γ u r)
    {s : ∀ a, (r a).child.Restriction}
    (hs : Recorded Γ (M := fun a => (r a).child)
      (fun a => (u a).comp (r a).embed) s) :
    Recorded Γ u (fun a => (r a).comp (s a)) := by
  refine ⟨hs.child,?_⟩
  let n := fun a => (M a).coords.gens.length
  have hy := eval (h.liftFin n) (hr.liftFin n)
    (fun z => (M z.1).coords.gens.get z.2) (Elimination.all_rows
      (cs := fun a => (M a).coords.tests) (xs := fun a => (M a).coords.gens) h.width h.basis)
  have hz := eval (hr.child.liftFin n) (hs.liftFin n) _ hy
  exact Elimination.map_rows (l := fun a => (M a).coords.gens)
    (cs := fun a => (s a).child.coords.tests) (fun a => ((r a).comp (s a)).project)
    h.height hz

end Recorded
end GI.RAM.First.Quartic.Inflation.Affine.Principal
