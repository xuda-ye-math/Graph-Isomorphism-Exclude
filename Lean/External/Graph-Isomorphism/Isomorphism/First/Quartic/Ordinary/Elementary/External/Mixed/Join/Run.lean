module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Join.Place
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Join.Recover
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Outer.Cosets

@[expose] public section

/-!
# The ordinary branch after a successful alignment

Read the recursive archive, form the retained intersection for every
eligible element, then intersect each translated candidate with the
projected input coset. Recovery changes no recorded permutation. The
usual ordered merger therefore supplies the actual outgoing word.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut.Join

open Formula Image GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover
open GI.Position GI.Faithful GI.RAM.ShortRead

open GI.FiniteAlgebra.Transport

abbrev ambientCoset (z : Hit) := GeneratorCoset z.b.x.N.A.ambient

abbrev keep (z : Hit) (c : ambientCoset z) :=
  Coupling.pull z.b.x.N.R.recover ((input z.b) (Coupling.issue z.b.x.N.η z.z.q c)).answer

theorem merged (z : Hit) :
    z.ordinary.run z.service = GeneratorCoset.merge ((candidates z).map (keep z)) := by
  rw [result,combine,Coupling.join,Query.run_bind,Query.collectAt_run,Query.run,List.map_map]
  rfl

variable {α : Type} {Γ : Formula.Context α} {u : α → Hit}

theorem lastWord (h : Ready Γ u) (c : ∀ i, ambientCoset (u i))
    (w : Word Γ (fun i => Pullback.coset (u i).b.x.amb (c i))) :
    Word Γ (fun i => Pullback.reply (u i).b.x.act (keep (u i) (c i))) := by
  have left := h.coset.congr (fun i =>
    issueWord (u i).b.x.amb (u i).b.x.N.η (u i).z.q)
  have both := EqualizerRAM.ambientIntersection (fun i => (u i).b.x.N)
    (fun i => (u i).b.x.B.v) h.surface.visible.exposed
    (fun i => Coupling.issue (u i).b.x.N.η (u i).z.q (c i)) left w
  exact both.congr fun i => recoverWord (u i).b.x.amb (u i).b.x.N.η (u i).b.x.N.R.recover
    (u i).z.q (u i).b.x.N.R.recover_left (input (u i).b) (c i)

theorem finishWord (h : Ready Γ u)
    (w : Archive.Visible Γ (fun i => Pullback.coset (u i).b.x.amb)
      (fun i => candidates (u i))) :
    Word Γ (fun i => (u i).output) := by
  have outer : Outer.Input Γ (fun i => (u i).b.x.a) :=
    ⟨h.surface.visible.display,h.surface.visible.exposed⟩
  have n := @Archive.Visible.count α Γ (fun i => ambientCoset (u i))
    (fun i => Pullback.coset (u i).b.x.amb) (fun i => candidates (u i)) w
  have cs := @Archive.Visible.entries α Γ (fun i => ambientCoset (u i))
    (fun i => Pullback.coset (u i).b.x.amb) (fun i => candidates (u i)) w
  have rows := lastWord (α := Σ i, Fin (candidates (u i)).length)
    (Γ := Γ.bindFin fun i => (candidates (u i)).length) (u := fun z => u z.1)
    (h.liftFin fun i => (candidates (u i)).length) (fun z => (candidates (u z.1)).get z.2) cs
  have assembled := outer.collect (X := fun i => ambientCoset (u i))
    (fun i => candidates (u i)) (fun i => keep (u i)) n rows
  exact Word.congr assembled fun i => congrArg (Pullback.reply (u i).b.x.act) (merged (u i)).symm

theorem ordinary (op : UnitRAM.Serves) (budget : Budget) (h : Ready Γ u)
    (ans : Archive.Records Γ id (fun i => (u i).responses)) :
    Word Γ (fun i => (u i).output) :=
  finishWord (u := u) h (placeMany (u := u) op budget h ans)

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut.Join
