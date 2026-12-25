module

public import Isomorphism.SingleExponential.Auxiliary.Refinement.View
public import Isomorphism.SingleExponential.Auxiliary.Double.Series

@[expose] public section

/-!
# The seven variable fields of one refinement

The first two matrices contain a column for every coefficient
basis vector. Their headers recover the two ranks. In particular
no rank or semisimplicity certificate is read from the input.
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

section

variable {p : ℕ} [Fact p.Prime]
    {G O W : Type} [Group G] [Ring O] [Algebra (ZMod p) O]
    [Ring W] [Algebra (ZMod p) W] [Finite O]
    {B : Ground (ZMod p) O W} {T : Set G} {Z : Set Wˣ}

def packet (l : List G) (s : GI.Auxiliary.SingleExponential.Refinement.State B T Z) : Bits :=
  join (columns s.a.2 B.ambient.2 s.P.coeff.val.toLinearMap)
    (join (columns s.b.2 B.ambient.2 s.R.coeff.val.toLinearMap)
    (join (vector B.ambient.2 s.y.val)
    (join (matrix B.ambient.2 (l.map fun g => (s.P.lift g).val))
    (join (matrix B.ambient.2 (l.map fun g => (s.R.lift g).val))
    (join (vector B.residue.2 s.link.right.factor.val)
      (vector B.residue.2 s.link.left.factor.val))))))

end

private theorem count {m n : α → ℕ} {V : α → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    {b : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (V i)}
    {c : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (O i)}
    {f : ∀ i, V i → O i} (h : Word Γ (fun i => columns (b i) (c i) (f i))) :
    Num Γ m :=
  (Elimination.count h).congr fun i => by
    simp only [axes,Coordinates.fromBasis,List.length_map,List.length_finRange]

variable {G : α → Type} [∀ i, Group (G i)] [∀ i, Finite (O i)]
    {T : ∀ i, Set (G i)} {Z : ∀ i, Set (W i)ˣ}
    {B : ∀ i, Ground (ZMod (p i)) (O i) (W i)} {l : ∀ i, List (G i)}
    {s : ∀ i, GI.Auxiliary.SingleExponential.Refinement.State (B i) (T i) (Z i)}

theorem Current.pack (h : Current Γ l s) : Word Γ (fun i => packet (l i) (s i)) :=
  join_word h.first.images (join_word h.second.images (join_word h.target
    (join_word h.pLifts (join_word h.rLifts (join_word h.right h.left)))))

theorem Static.unpack (h : Static Γ B) (v : Word Γ (fun i => packet (l i) (s i))) :
    Current Γ l s := by
  have a := read_join v
  have b := read_join a.2
  have t := read_join b.2
  have e := read_join t.2
  have f := read_join e.2
  have u := read_join f.2
  exact ⟨⟨⟨h.algebra.prime,count a.1⟩,h.read.source,a.1⟩,
    ⟨⟨h.algebra.prime,count b.1⟩,h.read.source,b.1⟩,t.1,e.1,f.1,u.1,u.2⟩

theorem Current.weight (h : Current Γ l s) : Num Γ (fun i => (s i).weight) :=
  h.first.source.size.add h.second.source.size

theorem Current.length (h : Current Γ l s) : Num Γ (fun i => (l i).length) :=
  (Elimination.count h.pLifts).congr fun _ => List.length_map _

end GI.RAM.Auxiliary.SingleExponential.RefinementRAM
