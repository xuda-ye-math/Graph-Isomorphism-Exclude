module

public import Isomorphism.SingleExponential.Auxiliary.Access
public import GIReduce.Vector.Affine.SingleExponential.Scalar
public import GIMachine.Quartic.Affine.Nonunit.Basis

@[expose] public section

/-!
# The one-dimensional coefficient algebra and standard letter numbering

The scalar basis is the singleton list containing one. Multiplication
uses ordinary prime-field arithmetic. Renumbering the standard list of
letters by its ranks preserves both permutations and generator order.
-/

noncomputable section
namespace GI.RAM.Auxiliary.SingleExponential.Scalar

open Formula First First.Image GI.Faithful GI.FiniteAlgebra GI.RAM.Quartic
open Module MulOpposite GI.Position.Equalizer
open scoped GI.Auxiliary.Scalar

abbrev basis (p : ℕ) [Fact p.Prime] :=
  (Basis.singleton (Fin 1) (ZMod p)).map (opLinearEquiv (ZMod p))

theorem scalar_row {p : ℕ} [Fact p.Prime] (x : (ZMod p)ᵐᵒᵖ) :
    Elimination.row (Coordinates.fromBasis (basis p)).tests x =
      Codec.nat.put 1 ++ Codec.nat.put x.unop.val := by
  have eq : (basis p).coord 0 x = x.unop :=
    Basis.singleton_repr (Fin 1) (ZMod p) x.unop 0
  simp only [Elimination.row,Elimination.values,Coordinates.fromBasis,
    show List.finRange 1 = [0] by decide,List.map_cons,List.map_nil,eq]
  simp only [Codec.list,List.length_cons,List.length_nil,List.flatMap_cons,List.flatMap_nil,
    List.append_nil]

variable {α : Type} {Γ : Context α} {p n : α → ℕ} [∀ a, Fact (p a).Prime]

theorem read (x : ∀ a, (ZMod (p a))ᵐᵒᵖ)
    (h : Word Γ (fun a => Elimination.row (Coordinates.fromBasis (basis (p a))).tests (x a))) :
    Coeff Γ (fun a => (x a).unop) := by
  have h' := h.congr fun a => scalar_row (x a)
  have v := (h'.afterFields (Num.const _ 1)).congr fun a =>
    Restrict.after_one 1 (Codec.nat.put (x a).unop.val)
  exact v.headField.congr fun _ => by simpa only [List.append_nil] using field_zero _ []

theorem write (x : ∀ a, (ZMod (p a))ᵐᵒᵖ) (h : Coeff Γ (fun a => (x a).unop)) :
    Word Γ (fun a => Elimination.row (Coordinates.fromBasis (basis (p a))).tests (x a)) :=
  ((Num.const Γ 1).put.append h.put).congr fun a => (scalar_row (x a)).symm

theorem visible (hp : Num Γ p) : Nonunit.Visible Γ (fun a => basis (p a)) := by
  refine ⟨hp,Num.const _ 1,write (fun _ => 1) (Coeff.one hp),?_⟩
  intro β Δ e h x y hx hy
  exact write _ ((read y hy).mul (read x hx) (hp.weaken h))

theorem coefficient {V : α → Type} [∀ a, AddCommGroup (V a)]
    [∀ a, Module (ZMod (p a)) (V a)]
    (b : ∀ a, Basis (Fin (n a)) (ZMod (p a)) (V a))
    (r : α → Fin 1) (s : ∀ a, Fin (n a)) (hp : Num Γ p)
    (hn : Num Γ n) (hs : Num Γ (fun a => (s a).val)) :
    Word Γ (fun a => Elimination.row (Coordinates.fromBasis (b a)).tests
      (op (Basis.singleton (Fin 1) (ZMod (p a)) (r a)) • b a (s a))) := by
  simp only [Basis.singleton_apply,op_one,one_smul]
  exact Nonunit.basis_row b s hp hn hs

theorem standard {m n : ℕ} {G : Type} [Group G] (l : List G)
    (u : G →* Perm n) (e : Fin n ≃ Fin m) (he : ∀ i, (e i).val = i.val) :
    (Codec.permutation m).list.put (l.map (e.permCongrHom.toMonoidHom.comp u)) =
      (Codec.permutation n).list.put (l.map u) := by
  have hn : n = m := by simpa using Fintype.card_congr e
  subst m
  have ee : e = Equiv.refl _ := Equiv.ext fun i => Fin.ext (he i)
  subst e
  rfl

theorem ordered {n : ℕ} {G : Type} [Group G] (l : List G) (u : G →* Perm n) :
    (Codec.permutation (Fintype.card (Fin n))).list.put
      (l.map ((Ordered.number (Positions.numbers n)).permCongrHom.toMonoidHom.comp u)) =
      (Codec.permutation n).list.put (l.map u) :=
  standard l u _ fun i => List.idxOf_finRange i

end GI.RAM.Auxiliary.SingleExponential.Scalar
