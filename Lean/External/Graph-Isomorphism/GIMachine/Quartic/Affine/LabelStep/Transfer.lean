module

public import GIMachine.Quartic.Affine.LabelStep.Orbit

@[expose] public section

/-!
# Constructing a restriction with projected spanning rows

For a restriction that keeps the images of the spanning list in
exact order, equivariance specifies every child matrix. Evaluate the
embedded generator in the parent and apply the recorded projection to
each resulting row. The child cocycle and target are zero.
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal.LabelStep

open Formula Image GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.RAM.Quartic

section Algebra

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d}

theorem image_eq (r : M.Restriction)
    (hg : r.child.coords.gens = M.coords.gens.map r.project) (g : r.child.G) :
    (images M (r.embed g)).map r.project = images r.child g := by
  rw [images, images, hg, List.map_map, List.map_map]
  exact List.map_congr_left fun v _ => r.equivariant g v

end Algebra

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    (h : Data Γ u x) (v : ∀ a, Descent.View (M a) (u a)) (r : ∀ a, (M a).Restriction)
    (hg : ∀ a, (r a).child.coords.gens = (M a).coords.gens.map (r a).project)
    (hw : Num Γ (fun a => (r a).child.coords.tests.length))
    (hp : Word Γ (fun a => projection (r a)))

include h v hg hw hp

set_option maxHeartbeats 540000 in
theorem action (g : ∀ a, (r a).child.G)
    (hs : Scan.Table Γ (fun a => u a ((r a).embed (g a)))) :
    Word Γ (fun a => imageWord (r a).child (g a)) := by
  let l := fun a => images (M a) ((r a).embed (g a))
  let n := fun a => (l a).length
  have hi : Word Γ (fun a => Elimination.rows (M a).coords.tests (l a)) :=
    (h.evaluate (fun a => (v a).faithful) (fun a => (r a).embed (g a)) hs).1
  have H := h.liftFin n
  have each := Operators.eval (Γ := Γ.bindFin n) (p := fun z => p z.1)
    (V := fun z => (M z.1).V) (W := fun z => (r z.1).child.V)
    (fun z => (M z.1).coords) (fun z => (r z.1).child.coords.tests)
    (fun z => (r z.1).project) (fun z => (l z.1).get z.2) H.prime H.width (hw.liftFin n)
    H.basis (hp.liftFin n) (Elimination.all_rows (cs := fun a => (M a).coords.tests)
      (xs := l) h.width hi)
  apply (Elimination.map_rows (p := p) (V := fun a => (r a).child.V)
    (I := fun a => (M a).V) (l := l) (cs := fun a => (r a).child.coords.tests)
    (fun a => (r a).project) (Elimination.count hi) each).congr
  exact fun a => congrArg (Elimination.rows (r a).child.coords.tests)
    (image_eq (r a) (hg a) (g a))

theorem transfer (hl : PermList Γ (fun a => (r a).child.gens.map ((u a).comp (r a).embed))) :
    Recorded Γ u r := by
  let l := fun a => (r a).child.gens
  let f := fun a => ⇑((u a).comp (r a).embed)
  let n := fun a => (l a).length
  have hn := Atom.Probe.count (l := l) (f := f) hl
  have hs := Atom.Probe.entries (l := l) (f := f) hl h.degree
  have hz := Elimination.zero_row (fun a => (r a).child.coords.tests) hw
  refine ⟨⟨h.prime, h.degree, hw, hl, ?_, ?_, ?_, hz⟩, hp⟩
  · exact hp.congr fun a => congrArg (Elimination.rows (r a).child.coords.tests) (hg a).symm
  · exact Elimination.map_rows (l := l) (cs := fun a => (r a).child.coords.tests)
      (fun a => (zeroJob (r a).child).f) hn (hz.liftFin n)
  · have hm := action (h.liftFin n) (fun z => v z.1) (fun z => r z.1)
      (fun z => hg z.1) (hw.liftFin n) (hp.liftFin n) (fun z => (l z.1).get z.2) hs
    exact collect Codec.nat.list.list l
      (fun a g => (images (r a).child g).map (values (r a).child.coords)) hn hm

end GI.RAM.First.Quartic.Inflation.Affine.Principal.LabelStep
