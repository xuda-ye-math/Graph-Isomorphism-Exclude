module

public import GIMachine.First.Quartic.Projection.Inflation.Affine.Data
public import GIMachine.Quartic.Elimination.Solve

@[expose] public section

/-!
# Computing the exact affine origin

For every spanning row this program constructs the ordered list of its
generator differences. The target is the ordered list of generator
displacements. The product coordinates concatenate the probe lists
without retaining the intermediate row-length fields. Elimination then
selects the same origin as the semantic solver, even when more than one
origin exists.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine

open Formula GI.Faithful GI.FiniteAlgebra GI.Vector.Affine
open GI.RAM.Quartic

section Product

variable {p n : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    (c : Coordinates (ZMod p) V) (z : Fin n → V)

theorem product_eq :
    Elimination.row (product c n).tests z =
      Codec.nat.put (n * c.tests.length) ++
        (List.ofFn fun i => fields (Elimination.values c.tests (z i))).flatten := by
  change Codec.nat.put (Elimination.values (product c n).tests z).length ++
    fields (Elimination.values (product c n).tests z) = _
  have hl : (Elimination.values (product c n).tests z).length = n * c.tests.length := by
    rw [Elimination.values,List.length_map,product_tests]
  rw [hl,List.ofFn_eq_map,← List.flatMap_def]
  simp only [Elimination.values,product,List.map_flatMap,List.map_map,fields,
    List.flatMap_assoc,List.flatMap_map]
  rfl

end Product

variable {α : Type} {Γ : Context α} {p d m n : α → ℕ} [∀ a, Fact (p a).Prime]

theorem product_word {V : α → Type} [∀ a, AddCommGroup (V a)]
    [∀ a, Module (ZMod (p a)) (V a)] (c : ∀ a, Coordinates (ZMod (p a)) (V a))
    (z : ∀ a, Fin (n a) → V a) (hn : Num Γ n) (hc : Num Γ (fun a => (c a).tests.length))
    (hz : Word (Γ.bindFin n) (fun y => Elimination.row (c y.1).tests (z y.1 y.2))) :
    Word Γ (fun a => Elimination.row (product (c a) (n a)).tests (z a)) := by
  let f := fun a i => fields (Elimination.values (c a).tests (z a i))
  have data : Word (Γ.bindFin n) (fun y => f y.1 y.2) :=
    (hz.afterFields (Num.const _ 1)).congr fun _ => Restrict.after_one _ _
  exact ((hn.mul hc).put.append (Word.tabulateFin hn (f := f) data)).congr
    fun a => (product_eq (c a) (z a)).symm

namespace Data

variable {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    (h : Data Γ u x)
include h

theorem values :
    Word Γ (fun a => Elimination.row (product (M a).coords (M a).gens.length).tests
      (x a).values) := by
  let k := fun a => (M a).gens.length
  exact product_word (fun a => (M a).coords) (fun a => (x a).values)
    h.count h.width ((h.liftFin k).offset Sigma.snd (Num.finIndex Γ k))

theorem image_row (i : ∀ a, Fin (M a).gens.length) (hi : Num Γ (fun a => (i a).val))
    (j : ∀ a, Fin (M a).coords.gens.length) (hj : Num Γ (fun a => (j a).val)) :
    Word Γ (fun a => Elimination.row (M a).coords.tests
      ((M a).action.act ((M a).gens.get (i a)) ((M a).coords.gens.get (j a)))) := by
  let k := fun a => (j a).cast (List.length_map
    (f := (M a).action.act ((M a).gens.get (i a)))).symm
  apply (Elimination.row_at h.width (h.image i hi) (i := k) hj).congr
  intro a
  simp only [images,k,List.get_eq_getElem,Fin.val_cast,List.getElem_map]

theorem difference (i : ∀ a, Fin (M a).gens.length) (hi : Num Γ (fun a => (i a).val))
    (j : ∀ a, Fin (M a).coords.gens.length) (hj : Num Γ (fun a => (j a).val)) :
    Word Γ (fun a => Elimination.row (M a).coords.tests
      (Job.coboundary (M a) ((M a).coords.gens.get (j a)) (i a))) :=
  Elimination.sub_row h.prime (h.image_row i hi j hj)
    (Elimination.row_at h.width h.basis (i := j) hj)

theorem coboundary_row
    (j : ∀ a, Fin (M a).coords.gens.length) (hj : Num Γ (fun a => (j a).val)) :
    Word Γ (fun a => Elimination.row (product (M a).coords (M a).gens.length).tests
      (Job.coboundary (M a) ((M a).coords.gens.get (j a)))) := by
  let k := fun a => (M a).gens.length
  exact product_word (fun a => (M a).coords)
    (fun a => Job.coboundary (M a) ((M a).coords.gens.get (j a))) h.count h.width
    ((h.liftFin k).difference Sigma.snd (Num.finIndex Γ k)
      (fun z => j z.1) (hj.liftFin k))

theorem coboundary :
    Word Γ (fun a => Elimination.rows (product (M a).coords (M a).gens.length).tests
      ((M a).coords.gens.map (Job.coboundary (M a)))) := by
  let l := fun a => (M a).coords.gens
  let k := fun a => (l a).length
  exact Elimination.map_rows (l := l)
    (cs := fun a => (product (M a).coords (M a).gens.length).tests)
    (fun a => Job.coboundary (M a)) h.height
    ((h.liftFin k).coboundary_row Sigma.snd (Num.finIndex Γ k))

theorem origin :
    Word Γ (fun a => Elimination.result (M a).coords.tests (x a).origin) :=
  Elimination.solve (fun a => (M a).coords) (fun a => product (M a).coords (M a).gens.length)
    (fun a => Job.coboundary (M a)) (fun a => (x a).values) h.prime h.width
    ((h.count.mul h.width).congr fun _ => (product_tests _ _).symm)
    h.basis h.coboundary h.values

end Data
end GI.RAM.First.Quartic.Inflation.Affine
