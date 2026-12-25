module

public import Isomorphism.Quartic.Affine.Recognize.Result
public import GIMachine.Quartic.Affine.Seed.Generators
public import GIMachine.Quartic.Affine.Seed.Coordinates

@[expose] public section

/-!
# Permutation coordinates from the recognized letters

Each loop of a row transport may be computed in an enlarged context.
Pulling back the seed and the degree bound suffices to repeat the same
letter computation there.
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.Seed

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.First.Affine.Chart

namespace Input

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    {w : ∀ a, (x a).Seed} (h : Input Γ u x w)
    (hd : Num Γ d) (hc : ∀ a, (w a).Large ((w a).label 1))

include h hd

theorem recognize_loops :
    Loops Γ (n := fun a => ((w a).recognize ((w a).label 1) (hc a)).n) u x w
      (fun a => ((w a).recognize ((w a).label 1) (hc a)).letters.comp
      ((w a).conjugation ((w a).label 1))) := by
  intro β Δ e r hr g hg
  have t := h.pull (Δ := Δ) e r hr
  exact t.recognize_loop (hd.pull e r hr) t.factorGens (fun z => hc (e z)) g hg

theorem recognize_coordinates :
    PermList Γ (fun a => (M a).gens.map
      ((Wreath.numbered (w a).points.length (MonoidHom.id _)).comp
        ((w a).coordinates ((w a).label 1)
          ((w a).recognize ((w a).label 1) (hc a)).letters))) :=
  h.coordinates (n := fun a => ((w a).recognize ((w a).label 1) (hc a)).n)
    (fun a => ((w a).recognize ((w a).label 1) (hc a)).letters)
    (h.recognize_size hd h.factorGens hc) (h.recognize_loops hd hc)

end Input

end GI.RAM.First.Quartic.Inflation.Affine.Seed
