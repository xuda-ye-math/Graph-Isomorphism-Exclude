module

public import GIMachine.First.Naturality
public import GIMachine.First.Interface
public import GIReduce.Table.First.Cost

@[expose] public section

/-!
# The first matrix from the graph packet alone

Both tests and every first-coordinate permutation are computed on
the visible columns. The proof identifies the exact ordered packets,
including repeated stabilizer generators and the chosen transporter.
-/

namespace GI.RAM.First

open GI.Faithful

variable {p x : ℕ}

def cell (ps : List (Window.Table p × Window.Table x)) (col : Fin x → ℕ) (i j : Fin x) :=
  if col i = col j then transport ps i j else none

theorem transport_length (ps : List (Window.Table p × Window.Table x)) (i j : Fin x)
    (z : GeneratorCoset (Window.Table p)) (hz : transport ps i j = some z) :
    z.generators.length ≤ x*(2*ps.length) := by
  rw [transport,Option.map_eq_some_iff] at hz
  obtain ⟨_,_,rfl⟩ := hz
  simp only [List.length_map]
  simpa only [Fintype.card_fin] using Sift.stabilizerList_length (action p x) i ps

theorem cell_length (ps : List (Window.Table p × Window.Table x)) (col : Fin x → ℕ) (i j : Fin x)
    (z : GeneratorCoset (Window.Table p)) (hz : cell ps col i j = some z) :
    z.generators.length ≤ x*(2*ps.length) := by
  unfold cell at hz
  split at hz
  · exact transport_length ps i j z hz
  · contradiction

end GI.RAM.First

namespace GI.Graph.Payload

open GI.RAM.First GI.Tables

variable {d : ℕ} (w : Payload) (h : GammaHat d w.baseGroup) (hf : w.FaithfulFirst)

theorem first_generators :
    (w.firstBase h hf).gens.map w.baseGroup.subtype = w.body.1 :=
  inside_map _ _ rfl

theorem first_transport (i j : Fin w.x) :
    (transporter (w.firstBase h hf) w.rowAction i j).map
      (GeneratorCoset.project (w.firstBase h hf).action) = transport w.body.1 i j := by
  let f := w.baseGroup.subtype
  let xs := (w.firstBase h hf).gens
  let ρ := action w.p w.x
  have hu : xs.map f = w.body.1 := w.first_generators h hf
  have hr : (Sift.orbitReps w.rowAction i xs).map f = reps w.body.1 i := by
    rw [← hu,reps]
    exact Sift.orbitReps_map ρ i f xs
  have hs : (Sift.stabilizerList w.rowAction i xs).map f =
      Sift.stabilizerList ρ i w.body.1 := by
    rw [← hu]
    exact Sift.stabilizerList_map ρ i f xs
  rw [transporter,transport,← hr,← hs,← Sift.find_image_map]
  simp only [Option.map_map,List.map_map]
  rfl

theorem first_matrix_data :
    w.firstMatrix h hf = cell w.body.1 w.body.2 := by
  funext i j
  rw [firstMatrix,stringEntry,cell]
  split
  · exact w.first_transport h hf i j
  · rfl

end GI.Graph.Payload
