module

public import GIReduce.Auxiliary.SingleExponential.Components.Covering.Make
public import Isomorphism.SingleExponential.Auxiliary.Components.Covering.Rows

@[expose] public section

/-!
# Realizing a complete numbered cover

The ambient, parent and object stabilizer presentations use the
original letter domain throughout. The only exponential capacity
required by the matching test is the number of subsets of that domain.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.CoverRAM

open Formula First First.Image
open GI.Faithful (Perm)
open GI.Position.Batches First.Quartic.Inflation First.Affine.Chart
open First.Quartic.LabelScheme GI.Auxiliary.SingleExponential.Components.Covering

variable {α : Type} {Γ : Context α} {s t : α → ℕ} {G : α → Type} [∀ i, Group (G i)]

variable [∀ i, Finite (G i)] (π : ∀ i, G i →* Perm (s i))
    (hi : ∀ i, Function.Injective (π i)) (K H : ∀ i, Subgroup (G i))
    (k : ∀ i, List ((K i).subgroupOf (H i))) (hk : ∀ i, listGroup (k i) = ⊤)
    (p : ∀ i, List (H i)) (hp : ∀ i, listGroup (p i) = ⊤)
    (l : ∀ i, List (G i)) (hl : ∀ i, listGroup (l i) = ⊤)
    {R : α → ℕ} (hR : ∀ i, 1 ≤ R i) (he : ∀ i, R i ≤ (K i).relIndex (H i))
    (hs : Num Γ s) (hb : Num Γ (fun i => 2^s i)) (hr : Num Γ R)
    (hκ : PermList Γ (fun i => (k i).map (((π i).comp (H i).subtype).comp
      ((K i).subgroupOf (H i)).subtype)))
    (hπ : PermList Γ (fun i => (p i).map ((π i).comp (H i).subtype)))
    (hg : PermList Γ (fun i => (l i).map (π i)))

include hs hb hr hκ hπ

include hp hR in
theorem global_list :
    PermList Γ (fun i => (globalList (π i) (hi i) (K i) (H i) (k i) (hk i) (p i) (he i)).map
      (π i)) := by
  have h := chosen_list (G := fun i => H i) (fun i => (π i).comp (H i).subtype)
    (fun i => (K i).subgroupOf (H i)) k hk hs hb hκ p hp hπ hr hR
    (fun i => (hi i).comp (H i).subtype_injective) he
  apply Word.congr h
  intro i
  dsimp only
  rw [globalList,List.map_map]
  rfl

include hg in
theorem display (hn : Num Γ (fun i => (H i).index)) :
    Display Γ π (fun i => make (π i) (hi i) (K i) (H i) (k i) (hk i) (p i) (hp i)
      (l i) (hl i) (hR i) (he i)) :=
  build π hi l hl (fun i => globalGroup (π i) (hi i) (K i) (H i) (he i))
    (fun i => globalList (π i) (hi i) (K i) (H i) (k i) (hk i) (p i) (he i))
    (fun i => global_top _ _ _ _ _ (hk i) _ (hp i) (hR i) (he i))
    (fun i => global_width _ _ _ _ (he i) (hR i)) hs ((cap_num hs hr).mul hn) hg
    (global_list π hi K H k hk p hp hR he hs hb hr hκ hπ)

omit hb hr hκ hπ in
include hg hi in
theorem single (a : ∀ i, List (G i)) (ha : ∀ i, listGroup (a i) = K i)
    (u : PermList Γ (fun i => (a i).map (π i))) (hn : Num Γ (fun i => (K i).index)) :
    Display Γ π (fun i => individual (K i) (a i) (ha i) (l i) (hl i)) :=
  build π hi l hl K a ha (fun _ => le_rfl) hs hn hg u

end GI.RAM.Auxiliary.SingleExponential.Components.CoverRAM
