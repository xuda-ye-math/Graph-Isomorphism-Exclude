module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Split.Matrix
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Split.Order
public import Isomorphism.First.Quartic.First.Linear.Jobs.Transport.Lookup

@[expose] public section

/-!
# Computing the permutation action from the block projections

The image of a label is uniquely determined by equivariance of its
nonzero projection. A scan over all labels uses the supplied matrices
in the original separating coordinates.
-/

noncomputable section

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.Split

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.Quartic.OrdinaryRAM.Regular.Layers
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open Presentation
open GI.RAM.First.Quartic.Inflation

namespace Scene

variable (x : Scene)

abbrev orbit := x.A.onBlocks x.S
abbrev moved (i : x.I) (g : x.N.G) := x.orbit.act i g

theorem distinct : Function.Injective x.S.cut := by
  intro i j eq
  by_contra hn
  apply x.S.nonzero i
  apply LinearMap.ext
  intro v
  have hs := x.S.orthogonal i j hn v
  rw [← eq,x.S.fixed] at hs
  exact hs

abbrev leftMatrix (j : x.I) (g : x.N.G) := (x.S.cut j).comp (x.N.action.act g)
abbrev rightMatrix (i : x.I) (g : x.N.G) := (x.N.action.act g).comp (x.S.cut i)

theorem carries (i j : x.I) (g : x.N.G) :
    Presentation.encoded x.parent (x.leftMatrix j g) =
      Presentation.encoded x.parent (x.rightMatrix i g) ↔ x.moved i g = j := by
  have full : (x.S.cut (x.moved i g)).comp (x.N.action.act g) =
      (x.N.action.act g).comp (x.S.cut i) := by
    apply LinearMap.ext
    intro v
    rw [LinearMap.comp_apply,LinearMap.comp_apply,← x.A.acts,← x.A.acts]
    exact x.S.move i (x.A.denote g) v
  unfold leftMatrix rightMatrix
  erw [(encoded_injective x.parent).eq_iff,← full]
  refine ⟨fun he => x.distinct (LinearMap.ext ?_),fun he => by rw [he]⟩
  intro v
  obtain ⟨u,rfl⟩ := (x.N.action.bijective g).surjective v
  exact DFunLike.congr_fun he.symm u

end Scene

namespace Input

variable {α β : Type} {Γ : Formula.Context α} {x : α → Scene} (h : Input Γ x)

include h

theorem liftFin (n : α → ℕ) :
    Input (Γ.bindFin n) (fun z => x z.1) := h.pull Sigma.fst some (fun _ _ => rfl)

theorem cut (i : ∀ a, (x a).I) (hi : Num Γ (fun a => (i a).val)) :
    Word Γ (fun a => encoded (x a).parent ((x a).S.cut (i a))) := by
  let l := fun a => List.finRange (x a).b
  let f := fun a j => linearRows (x a).N ((x a).S.cut j)
  have hc : Word Γ (fun a => Codec.nat.list.list.list.put ((l a).map (f a))) := by
    apply h.cuts.congr
    intro a
    rw [Scene.matrices,List.ofFn_eq_map]
  have hw := Jobs.Transport.Cursor.lookup (c := fun _ => Codec.nat.list.list)
    l f (fun _ => Jobs.Transport.Cursor.nat.list.list) hc
    (i := fun a => (i a).cast List.length_finRange.symm) hi
  apply hw.congr
  intro a
  simp only [l,f,List.get_eq_getElem,List.getElem_finRange]
  simp only [linearRows,encoded,GI.RAM.Quartic.Elimination.rows,List.map_map]
  rfl

theorem carries (i j : ∀ a, (x a).I) (g : ∀ a, (x a).N.G)
    (hi : Num Γ (fun a => (i a).val)) (hj : Num Γ (fun a => (j a).val))
    (hg : Scan.Table Γ (fun a => cover (x a).N (g a))) :
    Num Γ (fun a => bit ((x a).moved (i a) (g a) = j a)) := by
  let f := fun a => (x a).N.action.act (g a)
  have m := matrix h.data g hg
  have hl := product h.data (fun a => (x a).S.cut (j a)) f (h.cut j hj) m
  have hr := product h.data f (fun a => (x a).S.cut (i a)) m (h.cut i hi)
  apply (Affine.Principal.equal_num hl hr).congr
  exact fun a => congrArg bit (propext ((x a).carries (i a) (j a) (g a)))

theorem move (i : ∀ a, (x a).I) (g : ∀ a, (x a).N.G)
    (hi : Num Γ (fun a => (i a).val)) (hg : Scan.Table Γ (fun a => cover (x a).N (g a))) :
    Num Γ (fun a => ((x a).moved (i a) (g a)).val) := by
  let n := fun a => (x a).b
  have index := Num.finIndex Γ n
  have ok := (h.liftFin n).carries (fun z => i z.1) Sigma.snd (fun z => g z.1)
    (hi.liftFin n) index (hg.liftFin n)
  let f := fun a => (x a).moved (i a) (g a)
  apply (h.size.sumFin (f := fun a j => bit (f a = j) * j.val) (ok.mul index)).congr
  intro a
  rw [Finset.sum_eq_single_of_mem (f a) (Finset.mem_univ _)]
  · rw [bit_true rfl,one_mul]
  · intro j _ ne
    rw [bit_false (Ne.symm ne),zero_mul]

end Input

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Split
