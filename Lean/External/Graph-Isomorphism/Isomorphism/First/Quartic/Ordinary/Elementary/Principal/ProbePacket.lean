module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.ProbeData
public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Packet

@[expose] public section

/-!
# Serialization of the regular vector request

The probe has a trivial top but retains the full top degree. One
identity permutation is therefore emitted per kernel generator.
Both endpoint vectors are the identity of the operator algebra.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.Transport

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.Faithful
open GI.Vector.Homogeneous GI.Vector.Affine.Frame.Types GI.Abelian.Types
open scoped IsMulCommutative

variable {α : Type} {Γ : Formula.Context α} {d p u w t measure : α → ℕ}
    [∀ i, Fact (p i).Prime] {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0} (p i) (P i) (d i)}
    {f : ∀ i, (M i).G →* Perm (Fintype.card (P i))}
    {z : ∀ i, GI.Vector.Affine.Job (M i)}
    (h : Affine.Data Γ (M := M) f z) (v : ∀ i, Affine.Descent.View (M i) (f i))


variable (s : ∀ i, List (M i).G) [∀ i, (listGroup (s i)).Normal]
    (hs : ∀ i, (M i).action.Simple) (hn : ∀ i, 0 < (M i).dimension)
    (hc : Num Γ (fun i => (roster (M i) (s i) (hs i) (hn i)).length))
    (a : ∀ i, Labels (M i) (s i))
    (ha : Word Γ (fun i => Elimination.row (M i).coords.endomorphisms.tests (a i).val.val))

include h v hc ha

set_option maxHeartbeats 620000 in
theorem forProbe (A : ∀ i, Relative (regularFrame (M i) (s i) (a i)) (u i) (w i) (t i))
    (out : ∀ i, (A i).output = 1)
    (roots : ∀ i, (A i).roots = (regularFrame (M i) (s i) (a i)).gens)
    (hm : Num Γ measure) (hw : Num Γ w) (ht : Num Γ t)
    (hl : PermList Γ (fun i => (regularFrame (M i) (s i) (a i)).gens.map (A i).localPart))
    (hr : PermList Γ (fun i => (s i).map (f i))) :
    Word Γ (fun i => vectorWord (regularFrame (M i) (s i) (a i)) (A i) (measure i)
      (1 : (component (a i)).operators) (1 : (component (a i)).operators)) := by
  let R := fun i => regularFrame (M i) (s i) (a i)
  have c := h.typeRecord v s hs hn hc a ha
  have r := Affine.Data.probeData v s hs hn a c hr
  have hr' : PermList Γ (fun i => (A i).roots.map ((f i).comp (listGroup (s i)).subtype)) := by
    apply Word.congr r.perms
    intro i
    dsimp only
    rw [roots]
    rfl
  have ho : PermList Γ (fun i => (R i).gens.map (A i).output) := by
    apply Atom.Probe.mapTables (l := fun i => (R i).gens) (fun i => ⇑(A i).output) r.count
    apply Word.congr (Scan.Table.identity (ht.liftFin (fun i => (R i).gens.length)))
    intro z
    dsimp only
    rw [out]
    rfl
  let one := fun i => (1 : (component (a i)).operators)
  have h₁ := Affine.Data.probeOne s hs hn a c
  exact fromRelative r (fun i => (v i).probe (s i) (a i)) A one one hm hw ht ho hl hr' h₁ h₁

end GI.Quartic.Large.Linear.Jobs.Transport
