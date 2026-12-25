module

public import Isomorphism.LogSquared.CoordinateRAM.PointStationary

@[expose] public section

/-! # Read a product in the signed group through its lifted alphabet permutations -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.RAM.First.Quartic.LabelScheme
open GI.Vector.Source GI.RAM.First.Affine.Chart
open scoped _root_.Classical

namespace Support
variable {n : α → ℕ} (B : ∀ i, Fin 4 → Finset (Fin (n i)))

open GI.Vector.Affine
variable (J : ∀ i, Subgroup (Perm (n i))) (s : ∀ i, List (Perm (n i)))
    (hs : ∀ i, listGroup (s i) = J i)
    (hn : Num Γ n) (seen : Visible Γ B)

theorem translated {m : ℕ} (b : Fin 4 → Finset (Fin m)) (K : Subgroup (Perm m))
    (u v : Atoms.stabilizer b K) :
    (SmallImage.regular (Atoms.read b K)).act 1 u =
      (SmallImage.regular (Atoms.read b K)).act 1 v ↔
      Atoms.toFormal b K u = Atoms.toFormal b K v := by
  change 1 * Atoms.toFormal b K u = 1 * Atoms.toFormal b K v ↔ _
  rw [one_mul,one_mul]

include hn seen in
theorem compare (p : PermList Γ (fun i =>
    (lifts (B i) (J i) (s i) (hs i)).map (Atoms.stabilizer (B i) (J i)).subtype))
    (u : ∀ i, Atoms.stabilizer (B i) (J i)) (hu : Scan.Table Γ (fun i => (u i).val))
    (j k : ∀ i, Fin (lifts (B i) (J i) (s i) (hs i)).length)
    (hj : Num Γ (fun i => (j i).val)) (hk : Num Γ (fun i => (k i).val)) :
    Num Γ (fun i => bit (
      Atoms.toFormal (B i) (J i) ((lifts (B i) (J i) (s i) (hs i)).get (j i)) *
        Atoms.toFormal (B i) (J i) (u i) =
      Atoms.toFormal (B i) (J i) ((lifts (B i) (J i) (s i) (hs i)).get (k i)))) := by
  let l := fun i => lifts (B i) (J i) (s i) (hs i)
  let f := fun i (g : Atoms.stabilizer (B i) (J i)) => g.val
  have x := Atom.Probe.get (l := l) (f := f) p hn (i := j) hj
  have y := Atom.Probe.get (l := l) (f := f) p hn (i := k) hk
  have z := agreement B hn seen J Γ id id (fun _ _ => rfl)
    (fun i => (l i).get (j i) * u i) (fun i => (l i).get (k i)) (x.mul hu hn) y
  apply z.congr
  intro i
  apply congrArg bit
  apply propext
  rw [translated,map_mul]
  rfl

end Support

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
