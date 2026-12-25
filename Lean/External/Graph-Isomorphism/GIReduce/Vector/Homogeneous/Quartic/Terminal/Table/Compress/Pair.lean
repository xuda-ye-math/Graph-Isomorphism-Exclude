module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Compress.Base
public import GIReduce.Table.One.PairCost

@[expose] public section

/-!
# Preserving the exact single-block request format

For a pair on the original base, compression acts separately on the
two base generator lists. Each resulting list has length at most the
square of the base degree. The standard packet bound now applies using
only the original table measure.
-/

namespace GI.Vector.Homogeneous.Terminal.Compress

open GI.Faithful GI.Tables

variable {G L α : Type} [Group G] [Group L] {k s d n W : ℕ} {μ : G →* L} {r : Rates}

variable (R : Numbered k s G) (hk : 1 ≤ k) (a b : GeneratorCoset G)

def short (z : GeneratorCoset G) : GeneratorCoset G :=
  ⟨Fibers.compress R z.generators,z.rep⟩

theorem short_length (z : GeneratorCoset G) :
    (short R z).generators.length ≤ s ^ 2 := Fibers.compress_length _ _

def lifted (k : ℕ) (z : GeneratorCoset G) :=
  (z.project (Pair.embed G)).project
    (Wreath.map (Fin 1) (MonoidHom.inl G (noExtra k).group))

theorem pair_operand (z : GeneratorCoset G) :
    operand R (Pair.request hk a b).overBase (lifted k z) = lifted k (short R z) := by
  unfold operand
  have hw : (Pair.request hk a b).overBase.problem.q = 1 ∧
      (Pair.request hk a b).overBase.extra.degree = 0 := ⟨rfl,rfl⟩
  erw [ite_eq_left hw]
  have he : (lifted k z).generators.map (extract (Pair.request hk a b).overBase) =
      z.generators := by
    simp only [lifted,GeneratorCoset.project,List.map_map]
    erw [List.map_map]
    change z.generators.map id = z.generators
    rw [List.map_id]
  erw [he]
  simp only [lifted,short,GeneratorCoset.project,List.map_map]
  rfl

theorem pair_question :
    question R (Pair.request hk a b).overBase =
      (Pair.request hk (short R a) (short R b)).overBase := by
  let make := fun x y : GeneratorCoset (Wreath (G × (noExtra k).group) (Fin 1)) =>
    (⟨noExtra k,⟨1,le_rfl,hk,x,y⟩⟩ : Tables.Question k G)
  exact congrArg₂ make (pair_operand R hk a b a) (pair_operand R hk a b b)

def bits : ℕ := 13

theorem pair_size (t : Tables.Input G) :
    (question R (Pair.request hk a b).overBase).measure R ≤ t.measure R ^ bits := by
  rw [pair_question]
  exact Pair.size R hk _ _ t (short_length R a) (short_length R b)

end GI.Vector.Homogeneous.Terminal.Compress
