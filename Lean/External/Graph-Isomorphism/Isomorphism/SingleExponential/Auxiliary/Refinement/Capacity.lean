module

public import Isomorphism.SingleExponential.Auxiliary.Refinement.Packet

@[expose] public section

/-!
# A uniform polynomial bound throughout refinement

The coefficient bases are bounded by the fixed ambient dimension.
Both lift lists have the original length. The loop never stores a
history of older bases or a list of all group elements.
-/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.Auxiliary.SingleExponential.RefinementRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Refinement BasisRAM

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {O W : α → Type} [∀ i, Ring (O i)] [∀ i, Algebra (ZMod (p i)) (O i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]

open Double

def rowLimit (p m : ℕ) := m + 1 + m*p

def limit (p m n k : ℕ) :=
  4 * Elimination.capacity p m m + 2 * rowLimit p m +
    4 * Elimination.capacity p k m + 3 * rowLimit p n + 6

private theorem joined (a b : Bits) :
    (join a b).length = 2*a.length + 1 + b.length := by
  rw [join,First.Quartic.Inflation.Affine.Mixed.Replay.wrap,List.length_append,
    List.length_append,Codec.nat_length]
  omega

section

variable {p m n : ℕ} [Fact p.Prime] {V U : Type}
    [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup U] [Module (ZMod p) U]

theorem matrix_bound (b : Basis (Fin m) (ZMod p) V) (l : List V) {d : ℕ} (h : l.length ≤ d) :
    (matrix b l).length ≤ Elimination.capacity p d m := by
  have e := Elimination.rows_length (axes b).tests l
  simp only [axes,Coordinates.fromBasis,List.length_map,List.length_finRange] at e
  exact e.trans (Nat.add_le_add (Nat.add_le_add_right h _) (Nat.mul_le_mul_right _ h))

theorem column_bound (a : Basis (Fin n) (ZMod p) U) (b : Basis (Fin m) (ZMod p) V)
    (f : U → V) (h : n ≤ m) : (columns a b f).length ≤ Elimination.capacity p m m := by
  apply matrix_bound
  simpa only [axes,Coordinates.fromBasis,List.length_map,List.length_finRange] using h

theorem vector_bound (b : Basis (Fin m) (ZMod p) V) (v : V) :
    (vector b v).length ≤ rowLimit p m := by
  have h := Coeff.vector_length (axes b).tests (fun f => f v)
  simp only [axes,Coordinates.fromBasis,List.length_map,List.length_finRange] at h
  exact h

end

section

variable {p : ℕ} [Fact p.Prime]
    {G O W : Type} [Group G] [Ring O] [Algebra (ZMod p) O]
    [Ring W] [Algebra (ZMod p) W] [Finite O]
    {B : Ground (ZMod p) O W} {T : Set G} {Z : Set Wˣ}

theorem packet_length (l : List G) (s : GI.Auxiliary.SingleExponential.Refinement.State B T Z) :
    (packet l s).length ≤ limit p B.ambient.1 B.residue.1 l.length := by
  have ha := column_bound s.a.2 B.ambient.2 s.P.coeff.val.toLinearMap
    (GI.Auxiliary.SingleExponential.Refinement.State.width (B := B) s.a)
  have hb := column_bound s.b.2 B.ambient.2 s.R.coeff.val.toLinearMap
    (GI.Auxiliary.SingleExponential.Refinement.State.width (B := B) s.b)
  have ht := vector_bound B.ambient.2 s.y.val
  have hp := matrix_bound B.ambient.2 (l.map fun g => (s.P.lift g).val) (d := l.length)
    (le_of_eq (List.length_map _))
  have hr := matrix_bound B.ambient.2 (l.map fun g => (s.R.lift g).val) (d := l.length)
    (le_of_eq (List.length_map _))
  have hx := vector_bound B.residue.2 s.link.right.factor.val
  have hy := vector_bound B.residue.2 s.link.left.factor.val
  simp only [packet,limit,joined]
  omega

end

variable {G : α → Type} [∀ i, Group (G i)] [∀ i, Finite (O i)]
    {T : ∀ i, Set (G i)} {Z : ∀ i, Set (W i)ˣ}
    {B : ∀ i, Ground (ZMod (p i)) (O i) (W i)} {l : ∀ i, List (G i)}
    {s : ∀ i, GI.Auxiliary.SingleExponential.Refinement.State (B i) (T i) (Z i)}

theorem Current.limit_num (h : Current Γ l s) (v : Static Γ B) :
    Num Γ (fun i => limit (p i) (B i).ambient.1 (B i).residue.1 (l i).length) := by
  have hp := v.algebra.prime
  have m := v.algebra.size
  have n := v.residue.size
  have u := Elimination.capacity_num hp m m
  have t := Elimination.capacity_num hp h.length m
  have a := (m.add (Num.const Γ 1)).add (m.mul hp)
  have b := (n.add (Num.const Γ 1)).add (n.mul hp)
  exact (((((Num.const Γ 4).mul u).add ((Num.const Γ 2).mul a)).add
    ((Num.const Γ 4).mul t)).add ((Num.const Γ 3).mul b)).add (Num.const Γ 6)

end GI.RAM.Auxiliary.SingleExponential.RefinementRAM
