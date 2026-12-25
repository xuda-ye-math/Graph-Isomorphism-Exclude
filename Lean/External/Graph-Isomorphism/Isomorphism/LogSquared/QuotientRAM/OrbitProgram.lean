module

public import Isomorphism.LogSquared.QuotientRAM.Targets
public import Isomorphism.LogSquared.QuotientRAM.GroupProgram

@[expose] public section

/-! # Full orbits and complete point transporter cosets -/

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

def ask (s : List (Perm m)) (x y : Fin m) :=
  Codec.nat.put m ++ (Codec.nat.put x.val ++
    (Codec.nat.put y.val ++ (Codec.permutation m).list.put s))

def answer (s : List (Perm m)) (x y : Fin m) :=
  (Codec.permutation m).list.put (representatives s x) ++
    ((Codec.permutation m).list.put (hits s x y) ++
    (Codec.permutation m).list.put (compressGenerators (fixed s [x])))

structure Point where
  m : ℕ
  s : List (Perm m)
  x : Fin m
  y : Fin m

theorem points : CoreRAM.Polynomial (fun q : Point => ask q.s q.x q.y)
    (fun q => answer q.s q.x q.y) := by
  apply CoreRAM.polynomial
  intro α Γ e h
  let x := fun i => (e i).x
  let y := fun i => (e i).y
  unfold ask at h
  obtain ⟨n,h⟩ := readNat h
  obtain ⟨a,h⟩ := readNat h
  obtain ⟨b,h⟩ := readNat h
  have s : PermList Γ (fun i => (e i).s) := h
  have r := orbits n s x a
  have st := fixing n s (fun i => [x i])
    ((Num.const _ 1).put.append (a.put.append (Word.const _ [])))
  exact Word.append r (Word.append (select n r x y a b) (st.compressed n))

theorem transport :
    ∃ (p : RAM.Program) (b : ℕ), ∀ (m : ℕ) (s : List (Perm m)) (x y : Fin m),
      (representatives s x).length ≤ m ∧
      (∀ r ∈ representatives s x, r ∈ listGroup s) ∧
      (∀ g ∈ listGroup s, ∃ r ∈ representatives s x, r x = g x) ∧
      (∀ g, g ∈ listGroup s ∧ g x = y ↔
        ∃ r ∈ hits s x y, r⁻¹ * g ∈ listGroup (compressGenerators (fixed s [x]))) ∧
      RunsIn p (ask s x y) (answer s x y) (((ask s x y).length+2)^b) := by
  obtain ⟨p,b,run⟩ := points
  refine ⟨p,b,fun m s x y => ?_⟩
  obtain ⟨l,a,c⟩ := covers s x
  exact ⟨l,a,c,transports s x y,run ⟨m,s,x,y⟩⟩

end Calculus

end GI.LogSquared.QuotientChief
end
