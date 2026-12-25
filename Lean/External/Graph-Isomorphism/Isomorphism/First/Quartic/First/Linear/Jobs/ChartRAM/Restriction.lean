module

public import GIReduce.Abelian.Preliminary.Cover.Restriction
public import GIMachine.Quartic.Affine.Advance.Sum
public import Isomorphism.First.Alternative.Short.Pullback.Lifts

@[expose] public section

/-!
# Restriction kernels from two columns of the lifted graph

The first column contains the source list followed by identities.
The second contains its images followed by the entire denominator.
Taking the kernel of the second projection in the disjoint action
and then reading the first projection gives the literal restricted
kernel list used in the chart.
-/

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Faithful.Linked.Presented.Side GI.Abelian.Preliminary.Cover
open GI.RAM.First.Quartic.Inflation.Affine.Principal

variable {α : Type} {Γ : Context α} {D H : α → Type}
    [∀ i, Group (D i)] [∀ i, Group (H i)] {m n : α → ℕ}
    (u : ∀ i, D i →* Perm (m i)) (v : ∀ i, H i →* Perm (n i))
    (s : ∀ i, List (D i)) (N : ∀ i, List (H i)) (a : ∀ i, D i → H i)
    (hs : PermList Γ (fun i => (s i).map (u i)))
    (hN : PermList Γ (fun i => (N i).map (v i)))
    (ha : PermList Γ (fun i => (s i).map fun x => v i (a i x)))
    (hm : Num Γ m) (hn : Num Γ n)

include hs hN hm in
theorem lifted_first : PermList Γ (fun i =>
    (lifted (s i) (N i) (a i)).map fun t => u i t.1) := by
  have h := SumRows.ones N hm (Atom.Probe.count (l := N) (f := fun i => v i) hN)
  apply Word.congr (hs.append h)
  intro i
  simp only [lifted,productGenerators,List.map_append,List.map_map,Function.comp_def,
    List.map_nil,List.nil_append,MonoidHom.inr_apply,map_one]

include ha hN in
theorem lifted_second : PermList Γ (fun i =>
    (lifted (s i) (N i) (a i)).map fun t => v i t.2) := by
  apply Word.congr (ha.append hN)
  intro i
  simp only [lifted,productGenerators,List.map_append,List.map_map,Function.comp_def,
    List.map_nil,List.nil_append,MonoidHom.inr_apply]

include hs hN ha hm hn in
theorem restricted (hu : ∀ i, Function.Injective (u i))
    (hv : ∀ i, Function.Injective (v i)) :
    PermList Γ (fun i => (restriction (s i) (N i) (a i) (u i) (v i)).map (u i)) := by
  let l := fun i => lifted (s i) (N i) (a i)
  let f := fun i => MonoidHom.snd (D i) (H i)
  let p := fun i => productAction (u i) (v i)
  have h₁ := lifted_first u v s N a hs hN hm
  have h₂ := lifted_second v s N a hN ha
  have h₃ : PermList Γ (fun i => (l i).map (p i)) :=
    SumRows.join l (fun i t => u i t.1) (fun i t => v i t.2) hm hn h₁ h₂
  have hk := ShortRead.Pullback.kernelList p v
    (fun i => productAction_injective _ _ (hu i) (hv i)) hv f l (hm.add hn) hn h₃ h₂
  let K := fun i => Lifts.kernelList (p i) (v i) (f i) (l i)
  have hl := Atom.Pointwise.left_list K (fun i t => u i t.1) (fun i => p i) hm hn hk
    (fun i t => SumRows.left (u i t.1) (v i t.2))
  apply Word.congr hl
  intro i
  simp only [restriction,List.map_map]
  rfl

end GI.Quartic.Large.Linear.Jobs.ChartRAM

