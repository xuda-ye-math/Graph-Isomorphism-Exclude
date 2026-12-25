module

public import GIMachine.Quartic.Solvable.Evaluate.Interface
public import GIMachine.Quartic.Solvable.Evaluate.Operations
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Read

@[expose] public section

/-!
# Evaluation of elements in a solvable input

The action has its own evaluation method requiring no displacement
information. This allows inspection of the linear representation
before constructing a particular affine problem.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable

open Formula GI.RAM.Quartic.Evaluate

private def linearTag (F : Frame) : Action where
  view := F.view
  p := F.p
  V := F.N.V
  ρ := F.N.action
  a := F.N.coords
  f := fun _ => 0
  law := by intro g h; rw [map_zero,add_zero]

private def affineTag (X : Job) : Action where
  view := X.view
  p := X.p
  V := X.N.V
  ρ := X.N.action
  a := X.N.coords
  f := X.x.f
  law := X.x.cocycle

variable {α : Type} {Γ : Context α} {F : α → Frame} {X : α → Job}

theorem Data.images (h : Data Γ F)
    (g : ∀ a, (F a).N.G) (hg : Scan.Table Γ (fun a => (F a).act (g a))) :
    Word Γ (fun a => (F a).rows ((F a).images (g a))) := by
  let n := fun i => (F i).N.gens.length
  have k : Known Γ (fun i => linearTag (F i)) := ⟨h.degree,h.prime,h.width,h.basis⟩
  exact (k.evaluate (fun i => (F i).N.gens) (fun i => (F i).N.generated) h.gens
    ((h.liftFin n).actionAt Sigma.snd (Num.finIndex Γ n)) (k.zero.liftFin n) g hg).1

theorem Data.apply (h : Data Γ F)
    (g : ∀ a, (F a).N.G) (hg : Scan.Table Γ (fun a => (F a).act (g a)))
    (v : ∀ a, (F a).N.V) (hv : Word Γ (fun a => (F a).row (v a))) :
    Word Γ (fun a => (F a).row ((F a).N.action.act (g a) (v a))) := by
  have k : Known Γ (fun i => linearTag (F i)) := ⟨h.degree,h.prime,h.width,h.basis⟩
  exact k.apply g (h.images g hg) v hv

theorem Input.displacement (h : Input Γ X)
    (g : ∀ a, (X a).N.G) (hg : Scan.Table Γ (fun a => (X a).act (g a))) :
    Word Γ (fun a => (X a).row ((X a).x.f (g a))) := by
  let n := fun i => (X i).N.gens.length
  have k : Known Γ (fun i => affineTag (X i)) := ⟨h.degree,h.prime,h.width,h.basis⟩
  exact (k.evaluate (fun i => (X i).N.gens) (fun i => (X i).N.generated) h.gens
    ((h.toData.liftFin n).actionAt Sigma.snd (Num.finIndex Γ n))
    ((h.liftFin n).offsetAt Sigma.snd (Num.finIndex Γ n)) g hg).2

theorem evaluates : Evaluates where
  images := Data.images
  apply := Data.apply
  displacement := Input.displacement

end GI.RAM.First.Quartic.Inflation.Solvable
