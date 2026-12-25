module

public import Isomorphism.LogSquared.QuotientRAM.Fixing

@[expose] public section

/-! # One bit program for membership, compression, stabilizers and binary order -/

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

namespace Calculus
open GI.Sift

open GI.Quartic.Large.Linear.Jobs.Transport

def input (s : List (Perm m)) (x : List (Fin m)) (g : Perm m) :=
  Codec.nat.put m ++ ((Codec.permutation m).list.put s ++
    (Codec.nat.list.put (x.map Fin.val) ++ (Codec.permutation m).put g))

def reply (s : List (Perm m)) (x : List (Fin m)) (g : Perm m) :=
  Codec.nat.put (bit (g ∈ listGroup s)) ++
    ((Codec.permutation m).list.put (compressGenerators s) ++
    ((Codec.permutation m).list.put (compressGenerators (fixed s x)) ++
     Binary.code (Nat.card (listGroup s))))

structure Query where
  m : ℕ
  s : List (Perm m)
  x : List (Fin m)
  g : Perm m

theorem program : CoreRAM.Polynomial (fun q : Query => input q.s q.x q.g)
    (fun q => reply q.s q.x q.g) := by
  apply CoreRAM.polynomial
  intro α Γ e h
  unfold input at h
  obtain ⟨m,u⟩ := readNat h
  obtain ⟨s,v⟩ := Explicit.Wire.readList u
  obtain ⟨x,g⟩ := Cursor.cut (fun _ => Cursor.nat.list)
    (x := fun i => (e i).x.map Fin.val) v
  have hg : Scan.Table Γ (fun i => (e i).g) := g
  have hf := fixing m s (fun i => (e i).x) x
  exact (s.member hg m).put.append (Word.append (s.compressed m)
    (Word.append (hf.compressed m) (size m s)))

theorem uniform :
    ∃ (p : RAM.Program) (b : ℕ), ∀ (m : ℕ) (s : List (Perm m)) (x : List (Fin m)) (g : Perm m),
      listGroup (compressGenerators s) = listGroup s ∧ (compressGenerators s).length ≤ m^2 ∧
      (∀ y, y ∈ listGroup (compressGenerators (fixed s x)) ↔
        y ∈ listGroup s ∧ ∀ i ∈ x, y i = i) ∧
      (compressGenerators (fixed s x)).length ≤ m^2 ∧
      RunsIn p (input s x g) (reply s x g) (((input s x g).length+2)^b) := by
  obtain ⟨p,b,run⟩ := program
  refine ⟨p,b,fun m s x g =>
    ⟨listGroup_compressGenerators s,short s,?_,short _,run ⟨m,s,x,g⟩⟩⟩
  intro y
  rw [listGroup_compressGenerators]
  exact fixed_iff s x y

end Calculus

end GI.LogSquared.QuotientChief
end
