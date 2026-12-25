module

public import Isomorphism.LogSquared.CoordinateRAM.DualRoster
public import GIReduce.LogSquared.Coordinates.PeelWalk

@[expose] public section

/-! # Equality and explicit list membership for a faithful cover -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic

variable {α : Type} {Γ : Formula.Context α}

namespace CoverPlay

open GI.LogSquared.Coordinates.Native.Peel
open GI.RAM.First.Affine.Chart GI.RAM.First.Quartic.Inflation.Affine
open scoped commutatorElement

variable {G : α → Type} [∀ i, Group (G i)]
    {m : α → ℕ} {u : ∀ i, G i →* Perm (m i)} {s : ∀ i, List (G i)}
    (inj : ∀ i, Function.Injective (u i))

include inj

theorem equal {x y : ∀ i, G i}
    (hx : Scan.Table Γ (fun i => u i (x i))) (hy : Scan.Table Γ (fun i => u i (y i))) :
    Num Γ (fun i => bit (x i = y i)) := by
  exact (Principal.equal_num hx hy).congr fun i =>
    congrArg bit (propext (((Codec.permutation (m i)).injective.comp (inj i)).eq_iff))

theorem regular :
    Seed.Matches Γ (fun i => Service.right (G i)) (fun _ => 1) u := by
  intro β Δ e v hv x y hx hy
  exact (equal (fun z => inj (e z)) (x := x) (y := y) hx hy).congr fun z => by
    change _ = bit (1 * x z = 1 * y z)
    rw [one_mul,one_mul]

theorem occurs (hm : Num Γ m) (hs : PermList Γ (fun i => (s i).map (u i)))
    {x : ∀ i, G i} (hx : Scan.Table Γ (fun i => u i (x i))) :
    Num Γ (fun i => bit (x i ∈ s i)) := by
  have count : Num Γ (fun i => (s i).length) := hs.count.congr fun _ => List.length_map _
  refine (someDigit (q := fun i j => (s i).get j = x i) count ?_).congr
    fun i => congrArg bit (propext List.mem_iff_get.symm)
  intro β Δ e v j hj
  have h := TensorPlay.memberAt (s := fun z => s (e z)) (u := fun z => u (e z))
    (hm.weaken v) (Word.weaken hs v) j hj
  exact equal (fun z => inj (e z)) (x := fun z => (s (e z)).get (j z))
    (y := fun z => x (e z)) h (Word.weaken hx v)

end CoverPlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
