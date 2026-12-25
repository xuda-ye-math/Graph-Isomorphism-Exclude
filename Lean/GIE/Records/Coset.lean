module

public import GIE.Records.Binary
public import GIE.Subsets.Run

@[expose] public section

/-! # Restoring an arbitrary right multiplier on the faithful points -/

noncomputable section
namespace GIE.Records

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Columns GIE.Transport GIE.Wire Equiv

open Weighted GI.RAM.First.Quartic.Inflation GIE.Machine
variable {ι : Type*} {v t : ι → ℕ} {G : ι → Type} [∀ i, Group (G i)]
  {x y : ι → Bits} {k : ℕ}

theorem restore (u : ∀ i, G i →* Perm (Fin (v i))) (z : ∀ i, Perm (Fin (v i)))
    (a : ∀ i, Option (GeneratorCoset (G i))) (h : Routine (k+1) t y (fun i => Solvable.reply (u i) (a i)))
    (ask : Transform x y) (size : Count x v)
    (mul : ∀ {α : Type} {Γ : Context α} (e : α → ι), Word Γ (fun i => x (e i)) →
      Scan.Table Γ (fun i => z (e i))) :
    Routine k t x (fun i => Solvable.reply (MonoidHom.id (Perm (Fin (v i))))
      ((a i).map (Fiber.place (u i) (z i)))) := by
  have r := h.call x (fun _ w => w) ask
  apply r.post
  intro α Γ f w
  obtain ⟨b,c⟩ := readPair w
  exact Subsets.place_word (G := fun i => Perm (Fin (v (f i)))) (H := fun i => G (f i))
    (v := fun i => v (f i)) (fun _ => MonoidHom.id _) (fun i => u (f i)) (fun i => z (f i))
    (fun i => a (f i)) (size f b) (mul f b) c

namespace Rows

structure Coset where
  q : Rows
  z : Perm (Fin q.v)
  pos : Perm (Fin q.u)

namespace Coset
variable (b : Coset)

def normalized : Rows := { b.q with Y := b.q.Y.map (Weighted.map (push b.pos)) }

def input := pair b.q.input (pair ((Codec.permutation _).put b.z) ((Codec.permutation _).put b.pos))

def solutions := (fun a => b.q.D.embedding a * b.z) ''
  {a | carries b.q.X b.q.Y (push (b.q.ρ a * b.pos)⁻¹)}

theorem exact : b.normalized.solutions =
    {a | carries b.q.X b.q.Y (push (b.q.ρ a * b.pos)⁻¹)} := by
  have inj : Function.Injective (push b.pos) := Function.LeftInverse.injective (push_inv b.pos)
  ext a
  change (∀ c x, mass b.q.X c x = mass (b.q.Y.map _) c (push (b.q.ρ a)⁻¹ x)) ↔ _
  apply forall_congr'
  intro c
  apply forall_congr'
  intro x
  rw [mul_inv_rev,push_mul]
  exact iff_of_eq (congrArg (fun n => mass b.q.X c x = n)
    ((congrArg (mass (b.q.Y.map _) c) (push_cancel _ _).symm).trans
      (map_mass _ inj _ _)))

def solve (S : CoprimeSolver) : Fiber b.solutions (b.q.v*b.q.v) :=
  ((b.normalized.solve S).ofEq b.exact).image b.q.D.embedding b.z

end Coset
end Rows

end GIE.Records
