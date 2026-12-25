module

public import Isomorphism.LogSquared.DualRAM.Choice
public import GIMachine.Quartic.Aligned.Common.Size

@[expose] public section

/-! # A short input containing just the coordinates and generator images -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.ShortDual

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.RAM.Quartic.Aligned.Common
open GI.LogSquared.StraightLine
open GI.RAM.First.Quartic.Inflation.Solvable.Multiplicative (Data Inversion)
open scoped _root_.Classical commutatorElement

open GI.Vector.Coordinates.Alternating
open Module

open GI.Tables

namespace SlotInput

variable (z : SlotInput)

def request :=
  Codec.nat.put z.p ++ (Codec.nat.put z.j ++ (Codec.nat.put z.c.tests.length ++
    (Driver.frame ((Codec.permutation z.j).list.put z.labels) ++
      (Driver.frame (Elimination.rows z.c.tests z.c.gens) ++
        fields (z.matrices.map z.board.encode)))))

def measure := z.p + z.j + z.c.gens.length + z.c.tests.length + z.gens.length + 2

theorem short_input {n : ℕ} (h : 2 ≤ n) (p : z.p+1 ≤ n) (a : z.j+1 ≤ n)
    (b : z.c.gens.length ≤ n) (c : z.c.tests.length+1 ≤ n) (g : z.gens.length ≤ n) :
    z.request.length ≤ n^14 := by
  have l : z.labels.length ≤ n := by
    rw [labels,List.length_map,List.length_map]; exact g
  have perms := Size.list (Codec.permutation z.j) z.labels h
    (Size.one l) (by decide : 1 ≤ 2) (fun g _ => Size.permutation a g)
  have basis : (Elimination.rows z.c.tests z.c.gens).length ≤ n^5 :=
    Affine.rows_bound z.c h (by omega) (by omega) _ b
  have product : z.board.c.endomorphisms.tests.length ≤ n^2 := by
    rw [z.board.c.end_lengths.2,pow_two]
    exact Nat.mul_le_mul b (le_trans (Nat.le_succ _) c)
  have matrices : (fields (z.matrices.map z.board.encode)).length ≤ n^9 := by
    apply fields_bound (t := 1) (b := 6) h _ (Size.one (by rw [List.length_map,z.same_size]; exact l))
    intro w hw
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hw
    have up : n ≤ n^2 := Nat.le_self_pow (by decide) _
    rw [show (6:ℕ) = 2*3 by decide,pow_mul]
    exact Affine.row_bound z.board.c.endomorphisms (h.trans up)
      (((Nat.le_succ _).trans p).trans up) product (z.board.mat g)
  simp only [request,List.length_append,Codec.nat_length]
  exact Size.plus h (Size.one p) (Size.plus h (Size.one a) (Size.plus h (Size.one c)
    (Size.plus h (Affine.frame_bound h perms) (Size.plus h (Affine.frame_bound h basis) matrices))))

theorem short : z.request.length ≤ z.measure^14 := by
  apply z.short_input <;> unfold measure <;> omega

theorem read {α : Type} {Γ : Context α} (x : α → SlotInput)
    (w : Word Γ (fun i => (x i).request)) : Given Γ x := by
  unfold request at w
  obtain ⟨p,w⟩ := readNat w
  obtain ⟨j,w⟩ := readNat w
  obtain ⟨b,w⟩ := readNat w
  obtain ⟨l,w⟩ := Fields.split w
  obtain ⟨c,g⟩ := Fields.split w
  exact ⟨j,⟨p,b,c⟩,l,g⟩

end SlotInput

end GI.LogSquared.ShortDual
end
