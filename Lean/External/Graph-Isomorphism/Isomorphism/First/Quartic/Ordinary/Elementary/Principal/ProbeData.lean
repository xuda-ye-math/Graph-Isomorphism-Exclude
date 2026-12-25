module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.ProbeBasis

@[expose] public section

/-!
# A complete affine record for the regular module

Its generators are those of the old kernel. Its matrices are obtained
by left multiplication on the exposed operator basis. The displacement
and affine target are zero. The homogeneous request later supplies the
identity as both of its endpoints.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Data

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic GI.FiniteAlgebra
open GI.Vector.Affine.Frame.Types GI.Abelian.Types
open scoped IsMulCommutative

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} (h : Data Γ u x)
    (v : ∀ a, Descent.View (M a) (u a))

open GI.FiniteAlgebra.Solvable
variable [∀ i, DecidableEq (P i)]
    (s : ∀ i, List (M i).G) [∀ i, (listGroup (s i)).Normal]
    (hs : ∀ i, (M i).action.Simple) (hn : ∀ i, 0 < (M i).dimension)
    (a : ∀ i, Labels (M i) (s i))
    (recording : Principal.Recorded Γ u (fun i => componentRestriction (M i) (s i)
      (hs i) (hn i) (a i)))

include recording

variable (hr : PermList Γ (fun i => (s i).map (u i)))

include v hr

set_option maxHeartbeats 650000 in
theorem probeActions : Word Γ (fun i => matrices (regularFrame (M i) (s i) (a i))) := by
  let R := fun i => regularFrame (M i) (s i) (a i)
  let l := fun i => (R i).gens
  let k := fun i => (l i).length
  let f := fun i => (u i).comp (listGroup (s i)).subtype
  have hk := Atom.Probe.count (l := l) (f := fun i => ⇑(f i)) (probePerms s a hr)
  have hb := probeBasis v s hs hn a recording hr
  have he := probeEntries v s hs hn a recording hr
  have hm := Operators.regularAction (Γ := Γ.bindFin k) (p := fun z => p z.1)
    (G := fun z => ↥(listGroup (s z.1))) (V := fun z => ↥(part (a z.1)))
    (fun z => component (a z.1)) (fun z => (M z.1).partCoords (a z.1))
    (recording.child.prime.liftFin k) (recording.child.width.liftFin k)
    (recording.child.basis.liftFin k) (fun z => (l z.1).get z.2) he
    (fun z => (R z.1).coords.gens) (hb.liftFin k)
  exact collect Codec.nat.list.list l
    (fun i g => (images (R i) g).map (values (R i).coords)) hk hm

theorem probeData :
    Data Γ (M := fun i => regularFrame (M i) (s i) (a i))
      (fun i => (u i).comp (listGroup (s i)).subtype)
      (fun i => Principal.zeroJob (regularFrame (M i) (s i) (a i))) := by
  let R := fun i => regularFrame (M i) (s i) (a i)
  let l := fun i => (R i).gens
  let f := fun i => (u i).comp (listGroup (s i)).subtype
  have hp := probePerms s a hr
  have hw := probeWidth s hs hn a recording
  have hk := Atom.Probe.count (l := l) (f := fun i => ⇑(f i)) hp
  have hz := Elimination.zero_row (fun a => (R a).coords.tests) hw
  refine ⟨recording.child.prime,recording.child.degree,hw,hp,
    probeBasis v s hs hn a recording hr,?_,probeActions v s hs hn a recording hr,hz⟩
  exact Elimination.map_rows (l := l) (cs := fun a => (R a).coords.tests)
    (fun a => (Principal.zeroJob (R a)).f) hk (hz.liftFin _)


end GI.RAM.First.Quartic.Inflation.Affine.Data
