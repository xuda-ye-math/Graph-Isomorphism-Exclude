module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Linear.Dispatch.Operators

@[expose] public section

/-!
# Linear equations in endomorphism coordinates

A table of values of a linear map on a generating list also records
the values of the pulled-back coordinate tests on that list. Using
these tests for elimination retains the actual order of kernel rows.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM

open Formula Image GI.RAM.Quartic
open GI.RAM.Quartic.Aligned.Common
open GI.FiniteAlgebra.Transport

open GI.FiniteAlgebra
open Elimination (tests)

namespace Equations

variable {α : Type} {Γ : Formula.Context α}
    {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {V W : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module (ZMod (p i)) (W i)]
    (c : ∀ i, Coordinates (ZMod (p i)) (V i))
    (d : ∀ i, Coordinates (ZMod (p i)) (W i))

theorem kernel (T : ∀ i, V i →ₗ[ZMod (p i)] W i)
    (hp : Num Γ p) (hc : Num Γ (fun i => (c i).tests.length))
    (hd : Num Γ (fun i => (d i).tests.length))
    (hx : Word Γ (fun i => Elimination.rows (c i).tests (c i).gens))
    (ht : Word Γ (fun i => Elimination.rows (d i).tests ((c i).gens.map (T i)))) :
    Word Γ (fun i => Elimination.rows (c i).tests
      (kernelRows (c i).gens ((d i).tests.map fun t : W i →ₗ[ZMod (p i)] ZMod (p i) => ⇑(t.comp (T i))))) := by
  let probes := fun i => (d i).tests.map fun t => t.comp (T i)
  have hw : Word Γ (fun i => Elimination.rows (probes i) (c i).gens) := by
    apply ht.congr
    intro i
    rw [Elimination.rows,Elimination.rows,List.map_map]
    apply congrArg Codec.nat.list.list.put
    apply List.map_congr_left
    intro v _
    simp only [Elimination.values,probes,List.map_map,Function.comp_apply]
    rfl
  apply (Elimination.kernel_with probes (fun i => (c i).tests) (fun i => (c i).gens)
    hp (hd.congr (fun _ => (List.length_map _).symm)) hc hw hx).congr
  intro i
  simp only [tests,probes,List.map_map]
  rfl

theorem width (hc : Num Γ (fun i => (c i).tests.length)) :
    Num Γ (fun i => (c i).double.tests.length) :=
  (hc.add hc).congr (fun i => by simp only [Coordinates.double,List.length_append,List.length_map])

theorem pair (x y : ∀ i, V i)
    (hx : Word Γ (fun i => Elimination.row (c i).tests (x i)))
    (hy : Word Γ (fun i => Elimination.row (c i).tests (y i))) :
    Word Γ (fun i => Elimination.row (c i).double.tests (x i,y i)) := by
  let left := fun i => (c i).tests.map fun t => t.comp (LinearMap.fst (ZMod (p i)) (V i) (V i))
  let right := fun i => (c i).tests.map fun t => t.comp (LinearMap.snd (ZMod (p i)) (V i) (V i))
  apply Coeff.append_vector (cs := left) (ds := right) (v := fun i t => t (x i,y i))
  · apply hx.congr
    intro i
    simp only [Elimination.row,Elimination.values,Coeff.vector,left,List.map_map]
    rfl
  · apply hy.congr
    intro i
    simp only [Elimination.row,Elimination.values,Coeff.vector,right,List.map_map]
    rfl

end Equations

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM
