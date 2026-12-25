module

public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Read
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Additive.Full
public import GIMachine.Quartic.Solvable.Evaluate.Interface

@[expose] public section

/-!
# Restriction to a numbered subgroup and affine translation

Each new generator is evaluated once for its action and once for its
displacement. The translation of the target uses the inverse of the
coset representative on the same numbered points.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable

open Formula Image GI.RAM.Quartic

namespace Frame

variable (F : Frame) (s : List F.N.G)

theorem restrict_map {Y : Type} (f : F.N.G → Y) :
    ((F.restrict s).N.gens.map fun g => f g.val) = s.map f :=
  List.map_map.symm.trans (congrArg (List.map f) (Additive.member_projection _ s rfl))

theorem restrict_gens : (F.restrict s).N.gens.map (F.restrict s).act = s.map F.act :=
  F.restrict_map s F.act

theorem restrict_matrices :
    (F.restrict s).matrices = Codec.nat.list.list.list.put
      (s.map fun g => (F.images g).map F.values) :=
  congrArg Codec.nat.list.list.list.put (F.restrict_map s fun g => (F.images g).map F.values)

end Frame

variable {α : Type} {Γ : Context α}

namespace Data

variable {F : α → Frame} (h : Data Γ F) (ev : Evaluates)
    (s : ∀ a, List (F a).N.G) (hs : PermList Γ (fun a => (s a).map (F a).act))

include h ev hs

theorem restrict : Data Γ (fun a => (F a).restrict (s a)) := by
  refine ⟨h.prime,h.degree,h.width,?_,h.basis,?_⟩
  · apply Word.congr hs
    intro a
    exact congrArg (Codec.permutation _).list.put ((F a).restrict_gens (s a)).symm
  · let n := fun a => (s a).length
    have hn := Atom.Probe.count (l := s) (f := fun a => (F a).act) hs
    have ht := Atom.Probe.entries (l := s) (f := fun a => (F a).act) hs h.degree
    have hw := ev.images (h.liftFin n) (fun z => (s z.1).get z.2) ht
    apply (Affine.collect Codec.nat.list.list s
      (fun a g => ((F a).images g).map (F a).values) hn hw).congr
    intro a
    exact ((F a).restrict_matrices (s a)).symm

end Data

namespace Input

variable {X : α → Job} (h : Input Γ X) (ev : Evaluates)

include h ev

theorem displacements (s : ∀ a, List (X a).N.G)
    (hs : PermList Γ (fun a => (s a).map (X a).act)) :
    Word Γ (fun a => (X a).rows ((s a).map (X a).x.f)) := by
  let n := fun a => (s a).length
  have hn := Atom.Probe.count (l := s) (f := fun a => (X a).act) hs
  have ht := Atom.Probe.entries (l := s) (f := fun a => (X a).act) hs h.toData.degree
  have hw := ev.displacement (h.liftFin n) (fun z => (s z.1).get z.2) ht
  exact Elimination.map_rows (p := fun a => (X a).p) (V := fun a => (X a).N.V)
    (cs := fun a => (X a).N.coords.tests) (l := s) (fun a => (X a).x.f) hn hw

theorem offset (w : ∀ a, (X a).N.G) (hw : Scan.Table Γ (fun a => (X a).act (w a))) :
    Word Γ (fun a => (X a).row ((X a).x.offset (w a))) := by
  have hy := Elimination.sub_row (p := fun a => (X a).p) (V := fun a => (X a).N.V)
    (ds := fun a => (X a).N.coords.tests) (x := fun a => (X a).x.target)
    (y := fun a => (X a).x.f (w a)) h.toData.prime h.goal (ev.displacement h w hw)
  refine ev.apply h.toData (fun a => (w a)⁻¹) ?_
    (fun a => (X a).x.target - (X a).x.f (w a)) hy
  apply Word.congr (hw.inv h.toData.degree)
  intro a
  dsimp only
  rw [map_inv]

theorem restrict (s : ∀ a, List (X a).N.G)
    (hs : PermList Γ (fun a => (s a).map (X a).act))
    (w : ∀ a, (X a).N.G) (hw : Scan.Table Γ (fun a => (X a).act (w a))) :
    Input Γ (fun a => (X a).restrict (s a) (w a)) := by
  refine ⟨h.toData.restrict ev s hs,?_,h.offset ev w hw⟩
  apply (h.displacements ev s hs).congr
  intro a
  exact congrArg (X a).rows ((X a).toFrame.restrict_map (s a) (X a).x.f).symm

end Input
end GI.RAM.First.Quartic.Inflation.Solvable
