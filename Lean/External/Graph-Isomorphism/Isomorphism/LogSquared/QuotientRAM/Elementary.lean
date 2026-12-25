module

public import Isomorphism.LogSquared.QuotientRAM.Conjugation

@[expose] public section

/-! # The elementary abelian service with characteristic, lifts, row and matrix -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.QuotientChief
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical

variable {m : ℕ} (c : Cover (Fin m))

open GI.RAM.First.Quartic.Inflation.Affine.ChiefScan
open GI.RAM.Quartic.Elimination
open scoped Elementary IsMulCommutative

namespace Abelian
variable {c} (A : Abelian c)

open GI.Quartic.Large.Linear.Jobs.Transport

def request (g : c.group) (x : A.group) :=
  (Codec.permutation m).put (c.group.subtype g) ++
    ((Codec.permutation m).put (A.action x) ++ A.packet)

def output (g : c.group) (x : A.group) :=
  Codec.nat.put A.prime ++ (Codec.nat.put A.rank ++
    ((Codec.permutation m).list.put (A.lifts.map A.action) ++
      (A.valuesOf x ++ A.matrix g)))

structure Query where
  m : ℕ
  c : Cover (Fin m)
  A : Abelian c
  g : c.group
  x : A.group

theorem polynomial : CoreRAM.Polynomial (fun q : Query => q.A.request q.g q.x)
    (fun q => q.A.output q.g q.x) := by
  apply CoreRAM.polynomial
  intro α Γ e h
  let a := fun i => (e i).A
  let g := fun i => (e i).g
  let x := fun i => (e i).x
  unfold request at h
  obtain ⟨hg,h'⟩ := Cursor.cut (fun i => Cursor.perm (e i).m)
    (x := fun i => (e i).c.group.subtype (g i)) h
  obtain ⟨hx,h''⟩ := Cursor.cut (fun i => Cursor.perm (e i).m)
    (x := fun i => (a i).action (x i)) h'
  have v := exposed a h''
  exact v.prime.put.append ((rank_num a v).put.append (Word.append (list_visible a v)
    ((coordinate a v x hx).append (matrix_word a v g hg))))

/-- Matrices have one row per basis image, using the right action by
conjugation. Both the source vector and the acting element are arbitrary.
The cost includes reading the presentation and writing the lifted basis. -/
theorem uniform :
    ∃ (p : RAM.Program) (b : ℕ), ∀ (m : ℕ) (c : Cover (Fin m)) (A : Abelian c)
      (g : c.group) (x : A.group),
      A.prime.Prime ∧ A.prime ≤ m ∧ A.rank ≤ m^2 ∧
      (∀ i, A.vector (A.basisRep i) = A.basis i) ∧
      (∀ j, (A.orbitRow g j).toMul.val =
        (c.project g)⁻¹ * c.project (A.basisRep j).val * c.project g) ∧
      RunsIn p (A.request g x) (A.output g x) (((A.request g x).length+2)^b) := by
  obtain ⟨p,b,run⟩ := polynomial
  exact ⟨p,b,fun m c A g x => ⟨A.scan.val.prime,A.small,A.rank_le,A.represents,
    A.conjugation g,run ⟨m,c,A,g,x⟩⟩⟩

end Abelian

end GI.LogSquared.QuotientChief
end
