module

public import Isomorphism.SingleExponential.Auxiliary.Double.Packet

@[expose] public section

/-!
# A polynomial bound for a displayed comparison

The bound is independent of the original generator list length.
Each copy of a generator occurs after compression on the faithful
letter domain. The field cardinality never enters a bound.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Double

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra Module MulOpposite
open First.Quartic.Inflation First.Quartic.Inflation.Affine.Mixed
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

namespace Size

open GI.Tables.Size

variable {N p n : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    (hN : 2 ≤ N) (hp : p ≤ N)

include hN hp

theorem vector (cs : List (V →ₗ[ZMod p] ZMod p)) (h : cs.length ≤ N^4) (v : V) :
    (Elimination.row cs v).length ≤ N^6 :=
  (Coeff.vector_length cs (fun f => f v)).trans
    (header hN h (by decide : 1 ≤ 1) (one hp))

theorem matrix (cs : List (V →ₗ[ZMod p] ZMod p)) (h : cs.length ≤ N^4)
    (xs : List V) (hx : xs.length ≤ N^4) : (Elimination.rows cs xs).length ≤ N^11 :=
  (Coeff.matrix_length xs cs (fun x f => f x)).trans
    (header hN hx (by decide : 1 ≤ 6) (header hN h (by decide : 1 ≤ 1) (one hp)))

theorem table {A : Type} [Ring A] [Algebra (ZMod p) A]
    (b : Basis (Fin n) (ZMod p) A) (hn : n ≤ N^4) :
    (GI.RAM.Quartic.Affine.Radical.table b).length ≤ N^16 := by
  let l := List.finRange n
  let cs := (Coordinates.fromBasis b).tests
  have hs : cs.length ≤ N^4 := by
    simpa only [cs,Coordinates.fromBasis,List.length_map,List.length_finRange] using hn
  unfold GI.RAM.Quartic.Affine.Radical.table
  apply GI.Tables.Size.list Codec.nat.list.list _ hN (k := 4) (m := 11) _ (by decide)
  · intro w hw
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
    have eq := Size.matrix hN hp cs hs (l.map fun r => b i * b r)
      (by simpa only [l,List.length_map,List.length_finRange] using hn)
    rw [Elimination.rows,List.map_map] at eq
    exact eq
  · simpa only [List.length_map,List.length_finRange] using hn

end Size

namespace Job

variable (j : Job)

theorem cardinal : j.p ≤ j.volume := (Nat.le_succ _).trans j.characteristic

set_option maxHeartbeats 330000 in
theorem data_size : j.payload.length ≤ Adaptive.volume j.read j.env ^ 26 := by
  have h := j.floor
  have hs := j.characteristic
  have hk := j.extension_degree
  have k := Tables.Size.up h (Tables.Size.one ((Nat.le_succ _).trans hk)) (by decide : 1 ≤ 4)
  have n := Tables.Size.up h (Tables.Size.one j.width) (by decide : 1 ≤ 4)
  have cs := j.basis_width.le.trans n
  have mx (f : j.V → j.V) : (j.matrix f).length ≤ j.volume^11 :=
    Size.matrix h j.cardinal _ cs _ (by rw [List.length_map,List.length_finRange]; exact n)
  have pp : (Codec.nat.put j.p).length ≤ j.volume^1 := by
    rw [Codec.nat_length,pow_one]
    exact hs
  have kk : (Codec.nat.put j.k).length ≤ j.volume^1 := by
    rw [Codec.nat_length,pow_one]
    exact hk
  have field := Size.joined h pp (Size.joined h kk (Size.table h j.cardinal j.e k))
  have values := Size.joined h (Size.vector h j.cardinal _ cs j.q.source)
    (Size.vector h j.cardinal _ cs j.q.target)
  have a := Size.joined h (Size.table h j.cardinal j.a j.first_size)
    (Size.sequence h j.left j.first_size (fun i => mx (fun v => j.a i • v)))
  have b := Size.joined h (Size.table h j.cardinal j.c j.second_size)
    (Size.sequence h j.right j.second_size (fun i => mx (fun v => j.c i • v)))
  have hl := j.length.trans
    (Nat.pow_le_pow_left ((Nat.le_succ _).trans j.bound) 2)
  have labels := Tables.Size.list (Codec.permutation j.degree) (j.listed.map j.u) h
    ((List.length_map (f := j.u) (as := j.listed)).le.trans hl) (by decide : 1 ≤ 2)
    (fun g _ => Tables.Size.permutation j.bound g)
  have lifts := Size.sequence h (fun i => j.lift (j.listed.get i)) hl (fun i => mx (j.q.P.D.action.act (j.listed.get i)))
  have total := Size.joined h (Size.joined h field values)
    (Size.joined h (Size.joined h a b) (Size.joined h labels lifts))
  exact Tables.Size.up h total (by decide : _ ≤ 26)

end Job

end GI.RAM.Auxiliary.SingleExponential.Double
