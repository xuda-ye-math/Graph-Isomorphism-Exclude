module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Radical.Linear
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Radical.Price
public import GIReduce.Algebra.Finite.Cost.Bounds.Affine

@[expose] public section

/-!
# Linear-kernel cost at a fixed root

The radical search uses the table operation unit. Its image tests
are charged at the operator width of the original frame. The final
identity probe uses the expanded affine schedule. Compression is
charged at both ends and is performed on the original domain.
-/

namespace GI.Vector.Homogeneous.Terminal.Radical

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Tables GI.Bound GI.Quartic
open GI.FiniteAlgebra.PermutationProgram

set_option exponentiation.threshold 32768

variable {p d m n : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}

theorem widen (hn : N.Bounds n) (h : n ≤ m) : N.Bounds m := by
  have h₆ := Nat.pow_le_pow_left h 6
  exact ⟨hn.large.trans h,hn.characteristic,hn.degree.trans h₆,hn.width.trans h₆,
    hn.points.trans h₆,hn.gens.trans (Nat.pow_le_pow_left h _)⟩

theorem restrict (hn : N.Bounds n) (l : List N.G) (hl : l.length ≤ Fintype.card P ^ 2) :
    (N.restrict l).Bounds n := by
  refine ⟨hn.large,hn.characteristic,hn.degree,hn.width,hn.points,?_⟩
  change (asMembers _ l rfl).length ≤ n^12
  rw [asMembers,List.length_map,List.length_attach]
  exact hl.trans ((Nat.pow_le_pow_left hn.degree 2).trans_eq (pow_mul n 6 2).symm)

open GI.FiniteAlgebra.Dispatch.Cost.Power in
theorem compression (hn : 16 ≤ n) (hm : m ≤ n^6) :
    compressionRate m m ≤ n^4096 := by
  let B : Base := ⟨n,hn⟩
  let _ : Bound B m 6 := ⟨hm⟩
  have h := (inferInstance : Bound B (memberUnits m m (m*m)) _).bound
  exact Size.up (base_two B) h (by decide)

variable [DecidableEq P]

theorem compact (N : GI.Vector.Affine.Frame.{0,0} p P d) (s : List N.G) :
    Computes N.π (compress N.domain.points s) (N.domain.reduce s)
      (s.length * compressionRate (Fintype.card P) (Fintype.card P)) :=
  compress_spec N.π N.faithful N.domain.points N.domain.covers N.domain.length.le s

theorem Operator.short (h : Group.IsSolvable N.action.left.range)
    (hg : N.gens.length ≤ Fintype.card P ^ 2) : (Operator.kernel N h).length ≤ Fintype.card P ^ 2 := by
  have hs : (Operator.frame N h).gens.length ≤ Nat.card P * Nat.card P := by
    rw [Nat.card_eq_fintype_card,← sq]
    exact hg
  rw [Operator.kernel]
  cases he : (Operator.solve N h).answer with
  | none => exact Nat.zero_le _
  | some b =>
    have ht := Dispatch.Cost.affine_short (Operator.equation N h) hs b he
    rwa [Nat.card_eq_fintype_card,← sq] at ht

namespace Linear

variable (N)

theorem output_short :
    ((Operator.kernel (N.restrict (rows N)) (soluble N)).map
      (listGroup (rows N)).subtype).length ≤ Fintype.card P ^ 2 := by
  erw [List.length_map]
  apply Operator.short
  change (asMembers _ (rows N) rfl).length ≤ _
  rw [asMembers,List.length_map,List.length_attach]
  exact short N

def units :=
  let m := Fintype.card P
  (N.gens.length + m^2) * compressionRate m m +
    computeCost d m * (N.width+1)^6 +
    Dispatch.Cost.Transition.affine (Operator.equation (N.restrict (rows N)) (soluble N))

theorem priced (hd : 5 ≤ d) (hn : N.Bounds n) :
    units N ≤ (workScale d * n)^26716 := by
  obtain ⟨hw,hnw,hdw,_⟩ := envelope hd hn.large
  let W := workScale d * n
  have h₂ := (by decide : 2 ≤ 16).trans hw
  have hwN := widen hn hnw
  have hc := compression hw hwN.degree
  have hl := Size.add h₂ hwN.gens
    ((Nat.pow_le_pow_left hwN.degree 2).trans_eq (pow_mul W 6 2).symm)
  have hr := compute_priced hd hn.large hn.degree
  rw [computePrice,Monomial.eval,← mul_pow] at hr
  have ht : N.width + 1 ≤ W^7 := Size.plus h₂ hwN.width (Size.one (by omega))
  have hv := Size.mul hr ((Nat.pow_le_pow_left ht 6).trans_eq (pow_mul W 7 6).symm)
  have hf := Operator.units (N.restrict (rows N)) (soluble N)
    (restrict hwN _ (short N)) hdw
  exact Size.plus h₂ (Size.plus h₂ (Size.mul hl hc) hv) hf

end Linear
end GI.Vector.Homogeneous.Terminal.Radical
