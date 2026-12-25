module

public import GIE.Columns.Basis
public import GIE.Vectors.Program

@[expose] public section

/-! # Packing both vectors and the action on each generator into a paid query -/

noncomputable section
namespace GIE.Columns

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GI.FiniteAlgebra GIE.Transport GIE.Wire

variable {α : Type} {Γ : Context α} {n m u p : α → ℕ}

open GI.RAM.First.Quartic.Inflation GIE.Vectors
variable [∀ i, Fact (p i).Prime]
  {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
  (s : ∀ i, Space (ZMod (p i)) (V i))

theorem zero_word (hn : Num Γ (fun i => (s i).n)) :
    Word Γ (fun i => Elimination.row (s i).coords.tests 0) := by
  apply write_row s _ hn
  apply (Coeff.zero (Γ.bindFin fun i => (s i).n) (fun z => p z.1)).congr
  intro z
  rw [map_zero]
  rfl

theorem image_word (T : ∀ i, V i →ₗ[ZMod (p i)] V i)
    (hn : Num Γ (fun i => (s i).n))
    (h : Coeff ((Γ.bindFin fun i => (s i).n).bindFin fun z => (s z.1).n)
      (fun z => (s z.1.1).encode (T z.1.1 ((s z.1.1).basis z.1.2)) z.2)) :
    Word Γ (fun i => Elimination.rows (s i).coords.tests ((s i).coords.gens.map (T i))) := by
  apply (write_basis s (fun i j => T i ((s i).basis j)) hn h).congr
  intro i
  simp only [Space.coords,Coordinates.fromBasis,List.map_map]
  rfl

variable {G : α → Type} [∀ i, Group (G i)] [∀ i, DecidableEq (G i)]
  [∀ i, Finite (V i)] {v t : α → ℕ}

theorem write_query (D : ∀ i, Acting (G i) (v i) (t i))
    (ok : ∀ i, (p i).Coprime (Nat.card (G i))) (a : ∀ i, LinearRight (ZMod (p i)) (G i) (V i))
    (x y : ∀ i, V i) (hp : Num Γ p) (hn : Num Γ (fun i => (s i).n)) (hd : Present Γ D)
    (hx : Word Γ (fun i => Elimination.row (s i).coords.tests (x i)))
    (hy : Word Γ (fun i => Elimination.row (s i).coords.tests (y i)))
    (hm : Word (Γ.bindFin fun i => (D i).gens.length)
      (fun z => Elimination.rows (s z.1).coords.tests
        ((s z.1).coords.gens.map ((a z.1).act ((D z.1).gens.get z.2))))) :
    Word Γ (fun i => (Query.fromSpace (D i) (ok i) (s i) (a i) (x i) (y i)).input) := by
  apply Query.Read.write (z := fun i => Query.fromSpace (D i) (ok i) (s i) (a i) (x i) (y i))
  have zero := zero_word s hn
  have r := Elimination.map_rows (V := V) (p := p) (I := G) (l := fun i => (D i).gens)
    (cs := fun i => (s i).coords.tests) (fun _ _ => 0) hd.count
    (zero.liftFin (fun i => (D i).gens.length))
  have b := Affine.collect Codec.nat.list.list (fun i => (D i).gens)
    (fun i g => ((s i).coords.gens.map ((a i).act g)).map (Affine.values (s i).coords))
    hd.count hm
  exact ⟨hd.param,⟨hp,hd.degree,hn.congr fun i => (s i).width.symm,hd.perms,
    identity_rows s hp hn,r,b,zero⟩,hx,hy⟩

end GIE.Columns
