module

public import GIReduce.Auxiliary.Residue.Relations

@[expose] public section

/-!
# Certificates for the generated algebra isomorphisms

The image basis, final comparison and genuine group action are kept
for the component tests. The theorem gives the evaluations for every
element of the source algebra, including elements outside the initial
operator space.
-/

noncomputable section

namespace GI.Auxiliary.Residue

open Module GI.FiniteAlgebra TensorProduct
open scoped Pointwise

variable {F D : Type*} [Field F] [AddCommGroup D] [Module F D]
open GI.Position.Batches GI.Auxiliary.Common GI.FiniteAlgebra.Transport
variable {G : Type*} [Group G]
variable {A : Type*} [Ring A] [Algebra F A]
variable {B : Type*} [Ring B] [Algebra F B]

namespace Rule

variable (P : Rule F G D A B)

structure Certificate (n : ℕ) where
  data : Slice F G A B
  coords : IndexedBasis F data.U
  small : coords.1 ≤ n
  graph : ∀ g, (data.graph g).range = (P.combined g).toSubmodule

namespace Certificate

variable {P} {n : ℕ} (z : P.Certificate n)

include z

theorem all (g : G) : P.coherent g := fun y hy => z.data.valid g y ((z.graph g).ge hy)

theorem unique (g : G) : ∃! f, P.Extends g f := extension_iff.mp (z.all g)

theorem spans : z.data.U = P.subject.toSubmodule := by
  ext x
  constructor
  · intro h
    have hm : (z.data.graph 1 ⟨x,h⟩) ∈ P.combined 1 :=
      (z.graph 1).le ⟨_,rfl⟩
    exact (P.first_range 1).le (Subalgebra.mem_map.mpr ⟨_,hm,rfl⟩)
  · intro h
    obtain ⟨y,hy,he⟩ := (P.first_range 1).ge h
    obtain ⟨u,rfl⟩ := (z.graph 1).ge hy
    exact he ▸ (show (AlgHom.fst F A B) (z.data.graph 1 u) ∈ z.data.U from u.property)

def read (x : P.subject) : z.data.U := ⟨x.val,z.spans.ge x.property⟩

theorem evaluate {g : G} {f : P.subject ≃ₐ[F] P.target} (h : P.Extends g f)
    (x : P.subject) : (f x).val = z.data.last (z.data.action.act g (z.read x)) :=
  h.value _ _ ((z.graph g).le ⟨z.read x,rfl⟩)

end Certificate

variable [DecidableEq F] [Finite F] {s p k n m t : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
  (L : Access G s) (d : Basis (Fin k) (ZMod p) F)
variable (a : Basis (Fin n) F A) (b : Basis (Fin m) F B) (c : Basis (Fin t) F D)

def certify (hu : P.Unital) : Restriction P.coherent s ⊕ P.Certificate n :=
  match (P.relations L d a b c).outcome with
  | .inl z => .inl z
  | .inr z => .inr ⟨z.data,z.coords,z.small,by
      let := Module.Finite.of_basis a
      let := Module.Finite.of_basis b
      exact final_graph z.accurate hu (by rw [finrank_eq_card_basis a,Fintype.card_fin])⟩

def testExtensions (hu : P.Unital) : Test (fun g => ∃! f, P.Extends g f) s :=
  match P.certify L d a b c hu with
  | .inl z => .proper (z.weaken fun _ => extension_iff.mpr)
  | .inr z => .full z.unique

end Rule

end GI.Auxiliary.Residue
