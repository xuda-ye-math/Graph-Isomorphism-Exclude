module

public import Isomorphism.LogSquared.FrameRAM.TailBatch
public import Isomorphism.LogSquared.FrameRAM.TailMatrices

@[expose] public section

/-! # All bits of the binary affine job from the paired coset -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM.ListedPair

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.FiniteAlgebra.Transport GI.Position GI.Position.Batches
open scoped _root_.Classical

open GI.FiniteAlgebra GI.FiniteAlgebra.Dispatch
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.Faithful.Ordinary.Matching GI.Auxiliary.SingleExponential.Central.Encoding
open GI.RAM.Quartic.Elimination GI.RAM.QuarticProjection
namespace Tail
variable {α : Type} {Γ : Formula.Context α} {n m : α → ℕ}
    {S : α → Type} [∀ i, Group (S i)] {u : ∀ i, S i →* Perm (n i)}
    {ψ : ∀ i, S i →* Perm (m i)}

variable (h : Observe Γ u ψ) (hu : ∀ i, Function.Injective (u i))
    (hs : ∀ i, Group.IsSolvable (ψ i).range)
    (c : ∀ i, GeneratorCoset (S i × S i))
local notation "N₀" => fun i => frame (u i) (hu i) (ψ i) (hs i) (c i)
local notation "Q" => fun i => job (u i) (hu i) (ψ i) (hs i) (c i)

theorem members (hl : PermList Γ (fun i => (c i).generators.map (Wreath.square (u i)))) :
    PermList Γ (fun i => ((N₀) i).N.gens.map ((N₀) i).act) := by
  apply Word.congr hl
  intro i
  apply congrArg (Codec.permutation (n i + n i)).list.put
  refine Eq.trans ?_ (congrArg (fun w : (listGroup (c i).generators) →* Perm (n i+n i) =>
    (internal (c i).generators).map w) (act_eq (u i) (hu i) (ψ i) (hs i) (c i)).symm)
  exact (congrArg (List.map (Wreath.square (u i))) (internal_map (c i).generators).symm).trans
    (List.map_map)

include h

set_option maxHeartbeats 650000 in
theorem input (hl : PermList Γ (fun i => (c i).generators.map (Wreath.square (u i))))
    (hr : Scan.Table Γ (fun i => Wreath.square (u i) (c i).rep)) :
    Solvable.Input Γ (Q) := by
  have hg := members hu hs c hl
  have hd := h.degree.add h.degree
  let b := fun i => basis (m i)
  have hk := h.width.mul h.width
  have hw := Nonunit.basis_width (p := fun _ => 2) (V := fun i => space (m i)) b hk
  have hb := Nonunit.basis_rows (p := fun _ => 2) (V := fun i => space (m i)) b
    (Num.const Γ 2) hk
  refine ⟨⟨Num.const Γ 2,hd,hw,hg,hb,gather (F := N₀) hd hg ?_⟩,
    offsets (q := Q) hd hg ?_,?_⟩
  · intro β Δ e inc x hx
    have hx' : Scan.Table Δ (fun i => seen (u (e i)) (c (e i)) (x i)) :=
      Word.congr hx fun i => congrArg (fun v : (listGroup (c (e i)).generators) →* Perm (n (e i)+n (e i)) =>
        (Codec.permutation _).put (v (x i)))
        (act_eq (u (e i)) (hu (e i)) (ψ (e i)) (hs (e i)) (c (e i)))
    exact images (ψ := fun i => ψ (e i)) (h.width.weaken inc) (fun i => (x i).val)
      ((h.pull inc).table _ hx')
  · intro β Δ e inc x hx
    have hx' : Scan.Table Δ (fun i => seen (u (e i)) (c (e i)) (x i)) :=
      Word.congr hx fun i => congrArg (fun v : (listGroup (c (e i)).generators) →* Perm (n (e i)+n (e i)) =>
        (Codec.permutation _).put (v (x i)))
        (act_eq (u (e i)) (hu (e i)) (ψ (e i)) (hs (e i)) (c (e i)))
    exact difference (ψ := fun i => ψ (e i)) (h.width.weaken inc) (fun i => (x i).val)
      ((h.pull inc).table _ hx')
  · apply difference (ψ := ψ) h.width (fun i => (c i).rep⁻¹)
    apply h.table
    exact Word.congr (hr.inv hd) fun i => congrArg (Codec.permutation _).put
      (map_inv (Wreath.square (u i)) _).symm

end Tail

end GI.LogSquared.FrameRAM.ListedPair
end
