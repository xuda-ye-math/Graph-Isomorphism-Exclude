module

public import GIMachine.First.Align.Coset
public import GIMachine.First.Align.Submit
public import GIMachine.First.Naturality
public import GIReduce.Table.Block.Request

@[expose] public section

/-!
# Projection preserves the same ordered residuals

The first homomorphism can have a kernel. Orbit pruning depends only
on the parent action in the second coordinate. Both the chosen
transporter and the entire Schreier list are therefore its images.
-/

namespace GI.RAM.First.Align

open GI.Tables
open GI.Faithful (Numbered Perm)

variable {G : Type} [Group G] {d s m n : ℕ} (R : Numbered d s G)
    (σ : RightAction G (Fin m)) (a b : Fin m) (φ : G →* Perm n)

theorem projected :
    transport (R.gens.map (φ.prod σ.toPerm)) a b =
      (transporter R σ a b).map (GeneratorCoset.project φ) := by
  let f := φ.prod σ.toPerm
  let ρ := action n m
  have h : ρ.comap f = σ := by
    ext i g
    exact congrArg Fin.val (σ.inv_toPerm_apply g i)
  have hr := Sift.orbitReps_map ρ a f R.gens
  have hs := Sift.stabilizerList_map ρ a f R.gens
  have hf := Sift.find_image_map ρ a f (Sift.orbitReps σ a R.gens) b
  rw [h] at hr hs hf
  change transport (R.gens.map f) _ _ = _
  rw [transport,reps,transporter]
  change ((Sift.orbitReps ρ a _).find? _).map _ = _
  rw [← hr,← hf,← hs]
  simp only [Option.map_map,List.map_map]
  rfl

def values (l : List (σ.stabilizer a)) : List (Perm n) := l.map fun g => φ g.val

theorem projected_some {z : GeneratorCoset G} (hz : transporter R σ a b = some z) :
    reply (R.gens.map (φ.prod σ.toPerm)) a b =
      true :: coset (values σ a φ (Layer.stabilizerList R σ a)) (φ z.rep) := by
  have hg : z.generators = (Layer.stabilizerList R σ a).map (σ.stabilizer a).subtype := by
    rw [Layer.stabilizerList,inside_map]
    rw [transporter,Option.map_eq_some_iff] at hz
    obtain ⟨_,_,rfl⟩ := hz
    rfl
  rw [reply,projected,hz]
  change true :: coset (z.generators.map φ) (φ z.rep) = _
  rw [hg,List.map_map]
  rfl

theorem projected_none (hz : transporter R σ a b = none) :
    reply (R.gens.map (φ.prod σ.toPerm)) a b = [false] := by
  rw [reply,projected,hz]
  rfl

end GI.RAM.First.Align
