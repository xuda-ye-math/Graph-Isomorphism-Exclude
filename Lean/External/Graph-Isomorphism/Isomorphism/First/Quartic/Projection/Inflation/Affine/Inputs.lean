module

public import Isomorphism.First.Quartic.Projection.Inflation.Affine.Branches
public import GIMachine.First.Quartic.Projection.Inflation.Affine.Origin
public import GIMachine.First.Labels.Transform

@[expose] public section

/-!
# Forming the simple linear transporter request

The first output bit selects the branch. A principal call carries
the computed origin and the translated target in the original probes.
The public degree is kept in a separate frame for shortening.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Descent

open Formula GI.Vector.Affine GI.RAM.Quartic GI.RAM.Quartic.Aligned.Common

variable {i : ℕ}

namespace Leaf

variable (z : Leaf i)

def principal (v : z.M.V) : LinearCase i :=
  ⟨z,v,z.x.target + v⟩

def present := z.x.origin.isSome

def saved := Codec.nat.put z.m

def request (v : z.M.V) := Driver.frame z.saved ++ (z.principal v).packet

end Leaf

variable {α : Type} {Γ : Context α} (e : α → Leaf i)
    (h : Word Γ (fun a => (e a).input))

include h in
theorem data : Data Γ (M := fun a => (e a).M) (fun a => (e a).u) (fun a => (e a).x) := by
  exact Data.read (Labels.readNat (n := fun a => (e a).N)
    (x := fun a => packet (e a).u (e a).x) h).2

include h in
theorem tag : Word Γ (fun a => (e a).present :: (e a).input) := by
  apply ((((data e h).origin).iteTop (Word.bit Γ true) (Word.bit Γ false)).append h).congr
  intro a
  unfold Leaf.present
  cases (e a).x.origin <;> rfl

include h in
theorem request (v : ∀ a, (e a).M.V) (hv : ∀ a, (e a).x.origin = some (v a)) :
    Word Γ (fun a => (e a).request (v a)) := by
  have r := data e h
  have left : Word Γ (fun a => Elimination.row (e a).M.coords.tests (v a)) := by
    apply (r.origin.drop (Num.const Γ 1)).congr
    intro a
    rw [hv]
    rfl
  have right : Word Γ (fun a => Elimination.row (e a).M.coords.tests
      ((e a).x.target + v a)) := by
    apply Elimination.write_row r.width
    apply ((Elimination.all_values r.target).add (Elimination.all_values left)
      (r.prime.liftFin _)).congr
    intro z
    rw [map_add]
  exact (Fields.frame_word r.degree.put).append
    ((Fields.frame_word left).append ((Fields.frame_word right).append h))

end GI.RAM.First.Quartic.Inflation.Affine.Descent
