module

public import Isomorphism.Quartic.Affine.Digit.Interface
public import GIMachine.Quartic.Affine.Induced.Route

@[expose] public section

/-!
# Reading the residual equation in the original numbering

The current generators and target may vary during the restarts.
The parent and restriction give access to arbitrary actions, row
projections and local transporters.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Digit

open Formula Image GI.Faithful GI.RAM.Quartic GI.RAM.Quartic.Aligned.Common

variable {α β : Type} {Γ : Context α} {Δ : Context β} {i : ℕ}

structure Visible (Γ : Context α) (z : α → Case i) : Prop where
  parent : Data Γ (M := fun a => (z a).M) (fun a => (z a).u) (fun a => (z a).x)
  recorded : Principal.Recorded Γ (M := fun a => (z a).M)
    (fun a => (z a).u) (fun a => (z a).r)
  source : Word Γ (fun a => Elimination.row (z a).M.coords.tests (z a).v)
  target : Word Γ (fun a => Elimination.row (z a).M.coords.tests (z a).T.target)
  gens : PermList Γ (fun a => (z a).T.gens.map (z a).u)
  scale : Num Γ (fun a => (z a).N)

namespace Visible

variable {z : α → Case i}

theorem read (h : Word Γ (fun a => (z a).argument)) : Visible Γ z := by
  unfold Case.argument at h
  obtain ⟨hr,h⟩ := Fields.split h
  obtain ⟨hv,h⟩ := Fields.split h
  obtain ⟨ht,h⟩ := Fields.split h
  obtain ⟨hg,h⟩ := Fields.split h
  unfold Descent.Problem.input at h
  obtain ⟨hn,hp⟩ := Labels.readNat h
  exact ⟨Data.read hp,Principal.Recorded.read hr,hv,ht,hg,hn⟩

variable (h : Visible Γ z)
include h

theorem write : Word Γ (fun a => (z a).argument) :=
  (Fields.frame_word h.recorded.write).append ((Fields.frame_word h.source).append
    ((Fields.frame_word h.target).append ((Fields.frame_word h.gens).append
    (h.scale.put.append h.parent.write))))

theorem pull (e : β → α) (r : Γ.Key → Δ.Key) (hr : ∀ j b, Δ.val (r j) b = Γ.val j (e b)) :
    Visible Δ (fun b => z (e b)) :=
  ⟨h.parent.pull e r hr,h.recorded.pull e r hr,h.source.pull e r hr,h.target.pull e r hr,
    Word.pull h.gens e r hr,h.scale.pull e r hr⟩

theorem reindex (e : β → α) : Visible (Γ.reindex e) (fun b => z (e b)) :=
  h.pull e id (fun _ _ => rfl)

theorem liftFin (n : α → ℕ) : Visible (Γ.bindFin n) (fun b => z b.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem count : Num Γ (fun a => (z a).T.gens.length) :=
  h.gens.count.congr fun _ => List.length_map _

theorem entries :
    Scan.Table (Γ.bindFin fun a => (z a).T.gens.length)
      (fun b => (z b.1).u ((z b.1).T.gens.get b.2)) :=
  Atom.Probe.entries (l := fun a => (z a).T.gens) (f := fun a => (z a).u)
    h.gens h.parent.degree

theorem rows : Num Γ (fun a => (z a).r.reps.length) :=
  Induced.count h.parent (fun a => (z a).view) h.recorded

theorem act (g : ∀ a, (z a).M.G) (hg : Scan.Table Γ (fun a => (z a).u (g a)))
    (w : ∀ a, (z a).M.V) (hw : Word Γ (fun a => Elimination.row (z a).M.coords.tests (w a))) :
    Word Γ (fun a => Elimination.row (z a).M.coords.tests ((z a).M.action.act (g a) (w a))) :=
  Change.on_vector h.parent g w
    (h.parent.evaluate (fun a => (z a).view.faithful) g hg).1 hw

theorem row (j : ∀ a, (z a).r.Row) (hj : Num Γ (fun a => (j a).val))
    (w : ∀ a, (z a).M.V) (hw : Word Γ (fun a => Elimination.row (z a).M.coords.tests (w a))) :
    Word Γ (fun a => Elimination.row (z a).r.child.coords.tests ((z a).r.row (w a) (j a))) :=
  Induced.row h.parent (fun a => (z a).view) h.recorded j hj w hw

theorem outer (j : ∀ a, (z a).r.Row) (hj : Num Γ (fun a => (j a).val))
    (g : ∀ a, (z a).M.G) (hg : Scan.Table Γ (fun a => (z a).u (g a))) :
    Num Γ (fun a => ((z a).r.outer.act (j a) (g a)).val) :=
  Induced.outer_index h.parent (fun a => (z a).view) h.recorded j hj g hg

end Visible

end GI.RAM.First.Quartic.Inflation.Affine.Digit
