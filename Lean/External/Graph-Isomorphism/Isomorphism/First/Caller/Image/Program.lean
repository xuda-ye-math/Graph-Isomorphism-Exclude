module

public import Isomorphism.First.Caller.Layer.Interface
public import GIMachine.First.Image.Extract
public import GIMachine.First.Seed.Projection
public import GIReduce.Table.Fixed.Image

@[expose] public section

/-!
# The exact visible image of a fixed task

The task action can have a kernel. Compression is performed after passing
to its faithful permutation image. Its ordered generators agree with the
visible output of the numbered table program.
-/

namespace GI.Graph.FirstPlans.Frame.Layers

open GI.RAM GI.Tables

variable {d a p : ℕ} {H : Type} [Group H]

def imageData (x : Fixed.ImageTask d a) :=
  Codec.nat.put x.b ++ (Codec.permutation x.b).list.put (x.gens.map x.P.subtype)

theorem image_columns (y : Fixed.Task d a p H) :
    y.image.gens.map y.image.P.subtype = compressGenerators (y.base.gens.map y.action.toPerm) := by
  change (Fibers.compress y.raw y.raw.gens).map y.raw.action = _
  rw [Fibers.compress_map]
  unfold Fixed.Task.raw
  simp only [List.map_map]
  rfl

theorem image_eq (y : Fixed.Task d a p H) (c : Cells H y.b) :
    First.Image.code (packet y.base y.action c) = imageData y.image := by
  rw [First.Image.code, imageData, image_columns]
  have e : First.Image.generators (packet y.base y.action c) = y.base.gens.map y.action.toPerm := by
    simp only [First.Image.generators, packet, columns, List.map_map]
    rfl
  rw [e]
  rfl

structure ImageRoutine where
  program : ℕ → Program
  A : ℕ
  b : ℕ
  run : ∀ k {d a p : ℕ} {H : Type} [Group H] (y : Fixed.Task d a p H)
    (c : Cells H y.b) (u : State), First.low u → First.high k u →
    let data := (packet y.base y.action c).encode
    RunsTo (program k) (u.set 0 data) (u.set 0 (imageData y.image)) (A*(data.length+2)^b)

theorem image_program :
    ∃ (P : ℕ → Program) (A b : ℕ), ∀ k {d a p : ℕ} {H : Type} [Group H]
      (y : Fixed.Task d a p H) (c : Cells H y.b) (u : State), First.high k u →
      let data := (packet y.base y.action c).encode
      RunsTo (P k) (u.set 0 data) (u.set 0 (imageData y.image)) (A*(data.length+2)^b) := by
  obtain ⟨P,A,b,run⟩ := First.Image.program
  refine ⟨P,A,b,?_⟩
  intro k d a p H inst y c u hh data
  have h := run k (packet y.base y.action c) u hh
  rw [image_eq] at h
  exact h.mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _))

theorem image_exists : Nonempty ImageRoutine := by
  obtain ⟨P,A,b,run⟩ := image_program
  exact ⟨P,A,b,fun k _ _ _ _ _ y c u _ => run k y c u⟩

noncomputable def imageRoutine : ImageRoutine := Classical.choice image_exists

end GI.Graph.FirstPlans.Frame.Layers
