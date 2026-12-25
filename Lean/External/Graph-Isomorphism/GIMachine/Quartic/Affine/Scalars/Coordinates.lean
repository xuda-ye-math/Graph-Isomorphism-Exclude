module

public import GIReduce.Algebra.Finite.ExtensionRows.Tower
public import GIMachine.Quartic.Affine.Operators.Basis
public import GIMachine.Quartic.Affine.Scalars.Space

@[expose] public section

/-!
# Access to prime-field blocks of native coordinates

One rectangular change of basis suffices in both directions. A requested
native coefficient is the block with the requested major index.
-/

noncomputable section

namespace GI.RAM.Quartic

open Module GI.FiniteAlgebra Formula Elimination ExtensionRows

variable {α : Type} {Γ : Context α} {p n k : α → ℕ} [∀ i, Fact (p i).Prime]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]

theorem basis_residue {c : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)} {v : ∀ i, V i}
    (h : Word Γ (fun i => row (Coordinates.fromBasis (c i)).tests (v i)))
    {r : ∀ i, Fin (n i)} (hr : Num Γ (fun i => (r i).val)) :
    Coeff Γ (fun i => (c i).repr (v i) (r i)) := by
  let j : ∀ i, Fin (Coordinates.fromBasis (c i)).tests.length :=
    fun i => ⟨(r i).val,by simp [Coordinates.fromBasis]⟩
  apply (value_at h (j := j) hr).congr
  intro i
  simp [j,Coordinates.fromBasis]

theorem pack_residues (b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (V i)) (v : ∀ i, V i)
    (hk : Num Γ k)
    (hv : Coeff (Γ.bindFin k) (fun z => (b z.1).repr (v z.1) z.2)) :
    Word Γ (fun i => row (Coordinates.fromBasis (b i)).tests (v i)) := by
  let l := fun i => List.finRange (k i)
  let m := fun i => (l i).length
  let j := fun z : (i : α) × Fin (m i) => (l z.1).get z.2
  have hm : Num Γ m := hk.congr (fun _ => List.length_finRange.symm)
  let val := fun i j => (b i).coord j (v i)
  have u : Coeff (Γ.bindFin m) (fun z => val z.1 (j z)) := by
    apply hv.pull (fun z => ⟨z.1,j z⟩) id
    intro q z
    cases q with
    | none => simp [j,l]; rfl
    | some q => rfl
  apply (Coeff.write_vector (p := p) (cs := l) (v := val) hm u).congr
  intro i
  simp only [row,values,Coordinates.fromBasis,List.map_map,Function.comp_def]
  rfl

variable {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    [∀ i, Module (K i) (V i)] [∀ i, IsScalarTower (ZMod (p i)) (K i) (V i)]
    {b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}
    {a : ∀ i, Coordinates (ZMod (p i)) (V i)}
    {c : ∀ i, Basis (Fin (n i)) (K i) (V i)}

structure ScalarChart (Γ : Context α)
    (b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i))
    (a : ∀ i, Coordinates (ZMod (p i)) (V i))
    (c : ∀ i, Basis (Fin (n i)) (K i) (V i)) : Prop where
  space : ScalarSpace Γ b a
  vectors : Word Γ (fun i => rows (a i).tests (Coordinates.fromBasis (c i)).gens)

namespace ScalarChart

variable (h : ScalarChart Γ b a c)

include h

omit [∀ i, IsScalarTower (ZMod (p i)) (K i) (V i)] in
theorem size : Num Γ n :=
  (count h.vectors).congr fun i => by simp [Coordinates.fromBasis]

theorem columns :
    Word Γ (fun i => rows (a i).tests
      ((List.finRange (n i*k i)).map (tower (b i) (c i)))) :=
  (h.space.expand h.vectors).congr fun i => by rw [tower_rows]

theorem encode {v : ∀ i, V i} (hv : Word Γ (fun i => row (a i).tests (v i))) :
    Word Γ (fun i => row (Coordinates.fromBasis (tower (b i) (c i))).tests (v i)) :=
  Operators.toBasis a (fun i => tower (b i) (c i)) h.space.field.prime h.space.width
    (h.size.mul h.space.field.size) h.columns v hv

theorem decode {v : ∀ i, V i}
    (hv : Word Γ (fun i => row (Coordinates.fromBasis (tower (b i) (c i))).tests (v i))) :
    Word Γ (fun i => row (a i).tests (v i)) :=
  Operators.fromBasis a (fun i => tower (b i) (c i)) h.space.field.prime h.space.width
    (h.size.mul h.space.field.size) h.columns v hv

theorem digit {v : ∀ i, V i} (hv : Word Γ (fun i => row (a i).tests (v i)))
    {r : ∀ i, Fin (n i)} (hr : Num Γ (fun i => (r i).val))
    {s : ∀ i, Fin (k i)} (hs : Num Γ (fun i => (s i).val)) :
    Coeff Γ (fun i => (b i).repr ((c i).repr (v i) (r i)) (s i)) := by
  let t := fun i => finProdFinEquiv (r i,s i)
  have ht : Num Γ (fun i => (t i).val) := hs.add (h.space.field.size.mul hr)
  exact (basis_residue (h.encode hv) (r := t) ht).congr
    (fun i => tower_repr (b i) (c i) (v i) (r i) (s i))

omit [∀ i, IsScalarTower (ZMod (p i)) (K i) (V i)] in
theorem liftFin (m : α → ℕ) :
    ScalarChart (Γ.bindFin m) (fun z => b z.1) (fun z => a z.1) (fun z => c z.1) :=
  ⟨h.space.liftFin m,h.vectors.liftFin m⟩

theorem coefficient {v : ∀ i, V i} (hv : Word Γ (fun i => row (a i).tests (v i)))
    {r : ∀ i, Fin (n i)} (hr : Num Γ (fun i => (r i).val)) :
    Word Γ (fun i => row (Coordinates.fromBasis (b i)).tests ((c i).repr (v i) (r i))) :=
  pack_residues b (fun i => (c i).repr (v i) (r i)) h.space.field.size
    ((h.liftFin k).digit (v := fun z => v z.1) (hv.liftFin k) (r := fun z => r z.1)
      (hr.liftFin k) (s := Sigma.snd) (Num.finIndex Γ k))

end ScalarChart
end GI.RAM.Quartic
