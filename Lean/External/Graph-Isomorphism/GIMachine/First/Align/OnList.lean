module

public import GIMachine.First.Align.Project

@[expose] public section

/-!
# Alignment on the displayed generators alone

A relative cover need not satisfy the composition bound for the image.
The alignment program only needs the two actions and the original ordered
list. No bound on the composition factors enters the orbit computation.
-/

namespace GI.RAM.First.Align

open GI.Tables GI.Faithful

variable {G : Type} [Group G] {m n : ℕ} (s : List G)
    (σ : RightAction G (Fin m)) (a b : Fin m)

def onList : Answer G :=
  ((Sift.orbitReps σ a s).find? fun g => decide (σ.act a g = b)).map
    fun z => ⟨Sift.stabilizerList σ a s,z⟩

theorem onList_project (φ : G →* Perm n) :
    transport (s.map (φ.prod σ.toPerm)) a b =
      (onList s σ a b).map (GeneratorCoset.project φ) := by
  let f := φ.prod σ.toPerm
  let ρ := action n m
  have h : ρ.comap f = σ := by
    ext i g
    exact congrArg Fin.val (σ.inv_toPerm_apply g i)
  have hr := Sift.orbitReps_map ρ a f s
  have hs := Sift.stabilizerList_map ρ a f s
  have hf := Sift.find_image_map ρ a f (Sift.orbitReps σ a s) b
  rw [h] at hr hs hf
  change transport (s.map f) _ _ = _
  rw [transport,reps,onList]
  change ((Sift.orbitReps ρ a _).find? _).map _ = _
  rw [← hr,← hf,← hs]
  simp only [Option.map_map,List.map_map]
  rfl

end GI.RAM.First.Align
