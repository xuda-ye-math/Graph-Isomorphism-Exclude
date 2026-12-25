module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreDerived
public import GIMachine.First.Atom.Strip.Iterate

@[expose] public section

/-! # Merge in list order with a compressed suffix after each step -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.Position.Batches GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace PointBoard.Correction
open GI.FiniteAlgebra.Transport GI.LogSquared.Positions
variable {G P : α → Type} [∀ i, Group (G i)] [∀ i, DecidableEq (G i)]
    [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)] {n : α → ℕ}
    (D : ∀ i, GI.Service.Domain (G i) (P i)) (u : ∀ i, G i →* Perm (n i))
    (hu : ∀ i, Function.Injective (u i)) (hn : Num Γ n)
    (hp : Num Γ (fun i => Fintype.card (P i)))

open GI.LogSquared.Positions.Terminal

variable {Y : α → Type} (f : ∀ i, Y i → List (G i)) (l : ∀ i, List (Y i))

def segment (i : α) (j : ℕ) := merge (D i) (f i) ((l i).drop ((l i).length - j))

theorem extend (i : α) (j : Fin (l i).length) :
    segment D f l i (j.val+1) =
      (D i).reduce (f i ((l i).get j.rev) ++ segment D f l i j.val) := by
  have e : (l i).length - (j.val+1) = j.rev.val := by simp [Fin.rev]
  have prev : (l i).length - j.val = j.rev.val+1 := by omega
  rw [segment,e,List.drop_eq_getElem_cons j.rev.isLt,segment,prev]
  rfl

include hu hn hp in
theorem gather (hl : Num Γ (fun i => (l i).length))
    (one : ∀ {β : Type} {Δ : Formula.Context β} (e : β → α), Inclusion Γ Δ e →
      ∀ j : ∀ i, Fin (l (e i)).length, Num Δ (fun i => (j i).val) →
        PermList Δ (fun i => (f (e i) ((l (e i)).get (j i))).map (u (e i)))) :
    PermList Γ (fun i => (merge (D i) (f i) (l i)).map (u i)) := by
  let N := fun i => (l i).length
  let w := fun i j => (Codec.permutation (n i)).list.put ((segment D f l i j).map (u i))
  let Δ := (Γ.bindFin N).adjoin (fun z => w z.1 z.2.val)
  have inc : Inclusion Γ Δ Sigma.fst := ⟨some ∘ some,fun _ _ => rfl⟩
  have idx : Num Δ (fun z => z.2.rev.val) := by
    apply (((hl.liftFin N).sub ((Num.finIndex Γ N).add (Num.const _ 1))).pull
      (Δ := Δ) id some (fun _ _ => rfl)).congr
    intro z
    simp [Fin.rev,N]
  have old : PermList Δ (fun z => (segment D f l z.1 z.2.val).map (u z.1)) :=
    Word.input Δ none
  let s := fun z : Σ i, Fin (N i) => f z.1 ((l z.1).get z.2.rev) ++ segment D f l z.1 z.2.val
  have raw : PermList Δ (fun z => (s z).map (u z.1)) :=
    Word.congr ((one Sigma.fst inc (fun z => z.2.rev) idx).append old)
      fun _ => congrArg (Codec.permutation _).list.put (List.map_append ..).symm
  have step : Word Δ (fun z => w z.1 (z.2.val+1)) := by
    apply Word.congr (SelectionRAM.compact (fun z => (D z.1).ρ) (fun z => (D z.1).points)
      (fun z => u z.1) (fun z => (D z.1).faithful) (fun z => (D z.1).covers)
      (fun z => hu z.1) (hn.weaken inc) s raw)
    intro z
    unfold w
    rw [extend]
    rfl
  have start : Word Γ (fun i => w i 0) := by
    apply Word.congr (PermList.empty n)
    intro i
    simp only [w,segment,Nat.sub_zero,List.drop_length,merge,List.map_nil]
  have rp := Atom.Probe.space_num hn (hp.mul hp)
  have run := Word.iterateFin (v := w) start hl step rp (by
    intro i j _
    apply Atom.Probe.list_size
    rw [List.length_map,← pow_two]
    exact merge_bound ..)
  apply run.congr
  intro i
  simp only [w,segment,Nat.sub_self,List.drop_zero]

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
