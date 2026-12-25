module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Matrices
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Projection

@[expose] public section

/-!
# The affine equation on the orbit stabilizer

Evaluate on the original module first. Quotienting each matrix row
and displacement gives the action of the point stabilizer on the
orbit window. This also supplies the data needed for reply lifting.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.RAM.Quartic

namespace Source

variable (u : Source) (a b : u.Orbit)

abbrev cover := u.w.orbitCover u.s.gamma a u.task.leaf.simple u.hn
abbrev inputJob := u.w.orbitInput u.s.gamma a u.task.leaf.simple u.hn b

def coverView : Affine.Descent.View (u.cover a) (u.embed a) :=
  ⟨u.s.view.e,u.s.view.points,fun g => u.s.view.action g.val⟩

theorem cover_width : (u.cover a).coords.tests.length = u.N.coords.tests.length :=
  (u.w.orbit_lengths u.s.gamma a).2

theorem cover_images (g : u.stab a) :
    Affine.images (u.cover a) g = (Affine.images u.N g.val).map (u.window a).mkQ := by
  change (u.coords a).gens.map ((u.cover a).action.act g) = _
  erw [u.basis_eq,Affine.images,List.map_map,List.map_map]
  rfl

theorem target_eq : (u.window a).mkQ (u.ambientTarget a b) = (u.inputJob a b).target := rfl

end Source

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h

variable (a b : ∀ i, (u i).Orbit) (ha : Num Γ (fun i => (a i).val))
    (hb : Num Γ (fun i => (b i).val))

include ha

theorem evaluate (g : ∀ i, (u i).stab (a i))
    (hg : Scan.Table Γ (fun i => (u i).embed (a i) (g i))) :
    Word Γ (fun i => Affine.imageWord ((u i).cover (a i)) (g i)) ∧
    Word Γ (fun i => Affine.row ((u i).cover (a i)).coords
      (((u i).inputJob (a i) (b i)).f (g i))) := by
  obtain ⟨hm,hf⟩ := h.basic.leaf.evaluate (fun i => (u i).s.view.faithful)
    (fun i => (g i).val) hg
  refine ⟨?_,h.project a ha (fun i => (u i).job.f (g i).val) hf⟩
  apply (h.projectList a ha (fun i => Affine.images (u i).N (g i).val) hm).congr
  intro i
  exact congrArg (Elimination.rows ((u i).coords (a i)).tests)
    ((u i).cover_images (a i) (g i)).symm

theorem cover_generators : PermList Γ (fun i =>
    ((u i).cover (a i)).gens.map ((u i).embed (a i))) := by
  dsimp only [Source.cover,GI.Vector.Affine.Job.Seed.orbitCover]
  exact h.generators a ha

theorem cover_basis : Word Γ (fun i => Elimination.rows ((u i).cover (a i)).coords.tests
    ((u i).cover (a i)).coords.gens) := h.basis a ha

include hb

theorem cover_target : Word Γ (fun i => Elimination.row ((u i).cover (a i)).coords.tests
    ((u i).inputJob (a i) (b i)).target) := by
  apply (h.project a ha (fun i => (u i).ambientTarget (a i) (b i)) (h.ambientTarget a ha b hb)).congr
  intro i
  exact congrArg (Elimination.row ((u i).coords (a i)).tests) ((u i).target_eq (a i) (b i))

set_option maxHeartbeats 450000 in
theorem cover : Affine.Data Γ (M := fun i => (u i).cover (a i))
    (fun i => (u i).embed (a i)) (fun i => (u i).inputJob (a i) (b i)) := by
  refine Affine.Data.ofEvaluations (M := fun i => (u i).cover (a i))
    (u := fun i => (u i).embed (a i)) (x := fun i => (u i).inputJob (a i) (b i))
    h.basic.leaf.prime h.seed.degree
    (h.basic.leaf.width.congr fun i => ((u i).cover_width (a i)).symm)
    (h.cover_generators a ha) (h.cover_basis a ha) (h.cover_target a b ha hb) ?_
  intro β Δ e r he g hg
  exact (h.pull e r he).evaluate (fun t => a (e t)) (fun t => b (e t)) (ha.pull e r he) g hg

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect
