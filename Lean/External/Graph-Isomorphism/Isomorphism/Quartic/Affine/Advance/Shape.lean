module

public import Isomorphism.Quartic.Affine.Advance.Given

@[expose] public section

/-!
# Visible effects of the three perfect-layer choices

The recognition transcript contributes to the work counter in the
abstract algorithm. It changes no quotient row. Only the choice to
retain the natural action changes the letter packet.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.Quartic.Aligned.Common

namespace PerfectCase

variable {k a : ℕ} (z : PerfectCase k) (H : ∀ d, GI.Simple.ExceptionalAut.{0} d a)

def coordinates {n : ℕ} (f : MulAut (z.L.w.image z.factor) →* Perm n) :=
  (Wreath.numbered z.L.w.points.length (MonoidHom.id _)).comp
    (z.L.w.coordinates z.factor f)

def quotientRows (A : z.M.Advance z.K a (z.d+2+Nat.clog 2 z.N)) :=
  (Codec.permutation A.quotient.size).list.put (z.M.gens.map A.quotient.map)

def outputRows {n : ℕ} (f : MulAut (z.L.w.image z.factor) →* Perm n) :=
  (Codec.permutation (z.L.w.points.length + z.L.w.points.length*n)).list.put
    (z.M.gens.map (z.coordinates f))

theorem regular_shape (h : z.small a) :
    (z.step H).quotient.size =
        z.L.w.points.length + z.L.w.points.length * z.L.w.order z.factor ∧
      z.quotientRows (z.step H) = z.outputRows (z.L.w.smallEmbedding z.factor) ∧
      (z.step H).packet = Frame.Packet.skip z.K := by
  let goal := fun A : z.M.Advance z.K a (z.d+2+Nat.clog 2 z.N) =>
    A.quotient.size = z.L.w.points.length + z.L.w.points.length * z.L.w.order z.factor ∧
      z.quotientRows A = z.outputRows (z.L.w.smallEmbedding z.factor) ∧
      A.packet = Frame.Packet.skip z.K
  change goal (z.step H)
  unfold small factor at h
  dsimp only [step,Frame.PerfectLayer.advance]
  rw [dite_eq_left h]
  exact ⟨rfl,rfl,rfl⟩

theorem natural_shape (h : ¬z.small a) :
    (z.step H).quotient.size =
        z.L.w.points.length + z.L.w.points.length * (z.natural H h).n ∧
      z.quotientRows (z.step H) = z.outputRows (z.natural H h).letters ∧
      (z.kept H h → (z.step H).packet = z.L.keep z.factor (z.natural H h)) ∧
      (¬z.kept H h → (z.step H).packet = Frame.Packet.skip z.K) := by
  let goal := fun A : z.M.Advance z.K a (z.d+2+Nat.clog 2 z.N) =>
    A.quotient.size = z.L.w.points.length + z.L.w.points.length * (z.natural H h).n ∧
      z.quotientRows A = z.outputRows (z.natural H h).letters ∧
      (z.kept H h → A.packet = z.L.keep z.factor (z.natural H h)) ∧
      (¬z.kept H h → A.packet = Frame.Packet.skip z.K)
  change goal (z.step H)
  unfold small factor at h
  dsimp only [step,Frame.PerfectLayer.advance]
  rw [dite_eq_right h]
  split
  · next hr => exact ⟨rfl,rfl,fun _ => rfl,fun bad => (bad hr).elim⟩
  · next hr => exact ⟨rfl,rfl,fun good => (hr good).elim,fun _ => rfl⟩

end PerfectCase
end GI.RAM.First.Quartic.Inflation.Affine.Principal
