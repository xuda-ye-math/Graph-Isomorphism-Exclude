module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.LogSquared.BlockRAM.Evaluate
public import GIMachine.Quartic.Affine.Principal.Bits

@[expose] public section

/-!
# Application and composition of supplied matrices in redundant coordinates
-/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3600
set_option maxHeartbeats 850000

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.WideSplit

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.Quartic.OrdinaryRAM.Regular.Layers
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.RAM.Quartic.Elimination GI.FiniteAlgebra
open GI.RAM.First.Quartic.Inflation

namespace Presentation

variable {α β : Type} {Γ : Formula.Context α} {q : α → Jobs.Transport.Query}
    (h : Jobs.Transport.Data Γ q)

abbrev End (t : Jobs.Transport.Query) := Module.End (ZMod t.p) t.N.V

abbrev encoded (t : Jobs.Transport.Query) (f : End t) :=
  GI.RAM.Quartic.Elimination.rows t.N.coords.tests (t.N.coords.gens.map f)

theorem encoded_injective (t : Jobs.Transport.Query) : Function.Injective (encoded t) := by
  intro f g he
  have eq := Codec.nat.list.list.injective he
  rw [List.map_map,List.map_map] at eq
  have hg (v) (hv : v ∈ t.N.coords.gens) : (f - g) v = 0 := by
    rw [LinearMap.sub_apply,sub_eq_zero]
    exact GI.Vector.Affine.Frame.VectorPair.record_injective t.N (List.map_inj_left.mp eq v hv)
  exact sub_eq_zero.mp (LinearMap.ext (t.N.coords.zero_of_gens _ hg))

include h

theorem applyMatrix (f : ∀ i, End (q i)) (v : ∀ i, (q i).N.V)
    (hf : Word Γ (fun i => encoded (q i) (f i)))
    (hv : Word Γ (fun i => row (q i).N.coords.tests (v i))) :
    Word Γ (fun i => row (q i).N.coords.tests (f i (v i))) :=
  GI.RAM.Quartic.Operators.eval (p := fun i => (q i).p) (V := fun i => (q i).N.V)
    (W := fun i => (q i).N.V) (fun i => (q i).N.coords) (fun i => (q i).N.coords.tests)
    f v h.prime (width h) (width h) (basis h) hf hv

theorem atGenerators (f : ∀ i, End (q i)) (hf : Word Γ (fun i => encoded (q i) (f i))) :
    Word (Γ.bindFin (fun i => (q i).N.coords.gens.length))
      (fun z => row (q z.1).N.coords.tests (f z.1 ((q z.1).N.coords.gens.get z.2))) := by
  let l := fun i => (q i).N.coords.gens
  let n := fun i => (l i).length
  let xs := fun i => (l i).map (f i)
  let k := fun z : Σ i, Fin (n i) => z.2.cast (List.length_map (f z.1)).symm
  apply (row_at (Γ := Γ.bindFin n) (p := fun z => (q z.1).p)
    (V := fun z => (q z.1).N.V) (cs := fun z => (q z.1).N.coords.tests)
    (xs := fun z => xs z.1) (i := k) ((width h).liftFin n) (hf.liftFin n)
    (Num.finIndex Γ n)).congr
  intro z
  simp only [k,xs,l,List.get_eq_getElem,List.getElem_map,Fin.val_cast]

theorem product (f g : ∀ i, End (q i))
    (hf : Word Γ (fun i => encoded (q i) (f i)))
    (hg : Word Γ (fun i => encoded (q i) (g i))) :
    Word Γ (fun i => encoded (q i) ((f i).comp (g i))) := by
  let n := fun i => (q i).N.coords.gens.length
  have d : Jobs.Transport.Data (Γ.bindFin n) (fun z => q z.1) :=
    Jobs.Transport.Data.of_word (h.word.liftFin n)
  exact map_rows (p := fun i => (q i).p) (V := fun i => (q i).N.V)
    (l := fun i => (q i).N.coords.gens) (cs := fun i => (q i).N.coords.tests)
    (fun i => (f i).comp (g i)) (count (basis h))
    (applyMatrix d (fun z => f z.1) (fun z => g z.1 ((q z.1).N.coords.gens.get z.2))
      (hf.liftFin n) (atGenerators h g hg))

end Presentation

end GI.Quartic.Large.Linear.Jobs.VectorRAM.WideSplit
end
