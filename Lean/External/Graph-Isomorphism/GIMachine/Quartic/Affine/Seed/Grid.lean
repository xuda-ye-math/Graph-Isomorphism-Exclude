module

public import GIMachine.Quartic.Affine.Seed.Assignment
public import GIMachine.First.Restrict.Assemble
public import GIReduce.Vector.Affine.Assembly.Intersection

@[expose] public section

/-!
# Building the complete local matrix

The table at each pair of row indices includes its presence bit.
Both zero-length rows and absent entries use the ordinary matrix codec.
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.Seed

open Formula GI.Tables GI.Faithful GI.Vector.Affine

theorem project_id {n : ℕ} (r : Option (GeneratorCoset (Perm n))) :
    r.map (GeneratorCoset.project (Short.ambient n).action) = r := by
  cases r with
  | none => rfl
  | some b =>
    change some (b.project (MonoidHom.id _)) = some b
    simp only [GeneratorCoset.project,MonoidHom.coe_id,List.map_id,id_eq]

variable {α : Type} {Γ : Context α} {n : α → ℕ} (T : ∀ a, Grid (Perm (n a)))

theorem grid_word (hs : Num Γ n) (hq : Num Γ (fun a => (T a).rows))
    (hc : Word ((Γ.bindFin fun a => (T a).rows).bindFin fun z => (T z.1).rows)
      (fun b => Meet.tag ((T b.1.1).cell b.1.2 b.2))) :
    Word Γ (fun a => Meet.tag (independent (Short.ambient (n a)) (T a))) := by
  let q := fun a => (T a).rows
  let c := fun a => (Payload.cosetCodec (n a)).option
  let f := fun a i j => ((T a).cell i j).map (GeneratorCoset.project (Short.ambient (n a)).action)
  apply independent_word (fun a => Short.ambient (n a)) T hs hq
  apply Restrict.vector_word (c := fun a => (c a).vector (q a)) (f := f) hq
  apply Restrict.vector_word (c := fun z => c z.1) (f := fun z => f z.1 z.2) (hq.liftFin q)
  apply hc.congr
  intro b
  exact congrArg (c b.1.1).put (project_id _).symm

end GI.RAM.First.Quartic.Inflation.Affine.Seed
