module

public import GIE.Records.Translate
public import GIE.Model.Answers
public import GIMachine.Quartic.Affine.Short.Swaps

@[expose] public section

/-! # Incidence rows and vertex bijections of edge multisets -/

noncomputable section
namespace GIE.Hypergraph

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Columns GIE.Transport GIE.Wire Equiv
open GIE.Records GIE.Records.Weighted GI.RAM.First.Quartic.Inflation
open GIE.Machine GI.FiniteAlgebra.Transport

abbrev Edges (n : ℕ) := List (Finset (Fin n))
variable {r s n : ℕ}

def Isomorphism (X : Edges r) (Y : Edges s) (f : Fin r ≃ Fin s) : Prop :=
  List.Perm (X.map (fun e => e.map f.toEmbedding)) Y

def Generates (X : Edges n) (l : List (Perm (Fin n))) : Prop :=
  l.length ≤ n*n ∧ ∀ g, g ∈ listGroup l ↔ Isomorphism X X g

def Correct (X : Edges r) (Y : Edges s) (z : FullReply r s) : Prop :=
  (∀ f, z.1 = some f → Isomorphism X Y f) ∧
  (z.1 = none ↔ ¬ ∃ f, Isomorphism X Y f) ∧ Generates X z.2.1 ∧ Generates Y z.2.2

def rows (X : Edges n) : List (Weighted (Name n)) := X.map fun e => ⟨e,[],1⟩

theorem multiplicity (X : Edges n) (c : Bits) (e : Name n) :
    mass (rows X) c e = if c = [] then X.count e else 0 := by
  induction X with
  | nil => simp [mass,rows]
  | cons y X ih =>
    change contribution c e ⟨y,[],1⟩ + mass (rows X) c e = _
    rw [ih,List.count_cons]
    by_cases hc : c = []
    · subst c
      simp [contribution,Nat.add_comm]
    · simp [contribution,hc,Ne.symm hc]

def symmetric (n : ℕ) : Acting (Perm (Fin n)) n (max 5 n) where
  embedding := MonoidHom.id _
  faithful := Function.injective_id
  gens := Tables.swaps n
  generated := Tables.swaps_generate n
  small := GammaHat.perm (by simp)
  degree := le_max_left _ _

def query (X Y : Edges n) : Rows :=
  ⟨n,max 5 n,n,Perm (Fin n),symmetric n,MonoidHom.id _,rows X,rows Y⟩

theorem spec (X Y : Edges n) (a : Perm (Fin n)) :
    a ∈ (query X Y).solutions ↔ Isomorphism X Y a⁻¹ := by
  change carries (rows X) (rows Y) (push a⁻¹) ↔ List.Perm (X.map (push a⁻¹)) Y
  rw [List.perm_iff_count]
  have hinj : Function.Injective (push a⁻¹) := Function.LeftInverse.injective (push_inv a⁻¹)
  constructor
  · intro h x
    obtain ⟨e,rfl⟩ := (show Function.Surjective (push a⁻¹) from
      fun y => ⟨push a y,push_inv _ _⟩) x
    rw [List.count_map_of_injective _ _ hinj]
    simpa only [multiplicity,ite_true] using h [] e
  · intro h c x
    rw [multiplicity,multiplicity]
    have he := h (push a⁻¹ x)
    rw [List.count_map_of_injective _ _ hinj] at he
    rw [he]

theorem self (X : Edges n) : (1 : Perm (Fin n)) ∈ (query X X).solutions := by
  change carries (rows X) (rows X) (push (1 : Perm (Fin n))⁻¹)
  simp [carries]

end GIE.Hypergraph
