module

public import Isomorphism.LogSquared.MatchRAM.Graphs
public import Isomorphism.LogSquared.MatchRAM.Check

@[expose] public section

/-! # Comparing kernels using the paired images of a common generating list -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.MatchPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.ModelPlay
variable {a b : α → Deck}

theorem kernelAxis {X A B : Type} [Group X] [Group A] [Group B]
    (f : X →* A) (g : X →* B) (s : List X) (hs : listGroup s = ⊤) :
    (∀ y : B, (1,y) ∈ listGroup ((s.map f).zip (s.map g)) → y = 1) ↔ f.ker ≤ g.ker := by
  have zip : (s.map f).zip (s.map g) = s.map (f.prod g) := by
    clear hs
    induction s with
    | nil => rfl
    | cons x s ih =>
      rw [List.map_cons,List.map_cons,List.zip_cons_cons,ih]
      rfl
  rw [zip,listGroup_map,hs,Subgroup.map_top]
  constructor
  · intro h x hx
    exact MonoidHom.mem_ker.mpr (h (g x) ⟨x,Prod.ext (MonoidHom.mem_ker.mp hx) rfl⟩)
  · rintro h y ⟨x,e⟩
    have hx : f x = 1 := congrArg Prod.fst e
    have hy : g x = y := congrArg Prod.snd e
    exact hy.symm.trans (MonoidHom.mem_ker.mp (h (MonoidHom.mem_ker.mpr hx)))

theorem kernelLE {X : α → Type} [∀ i, Group (X i)]
    (f : ∀ i, X i →* (a i).G) (g : ∀ i, X i →* (b i).G)
    (s : ∀ i, List (X i)) (hs : ∀ i, listGroup (s i) = ⊤)
    (w : Ready Γ a) (v : Ready Γ b)
    (hf : Items Γ a (fun i => (s i).map (f i))) (hg : Items Γ b (fun i => (s i).map (g i))) :
    Num Γ (fun i => bit ((f i).ker ≤ (g i).ker)) := by
  suffices h : Num Γ (fun i => bit (∀ y : (b i).G,
      (1,y) ∈ listGroup (((s i).map (f i)).zip ((s i).map (g i))) → y = 1)) from
    h.congr fun i => congrArg bit (propext (kernelAxis (f i) (g i) (s i) (hs i)))
  apply v.all
  let n := size b
  have p := pair_mark (w.lift n) (v.lift n) (p := fun z => (1,row b z)) (w.lift n).one v.row
  have mem := PermList.member ((zipped w v hf hg).lift n) p ((paired w v).lift n).size
  have eq := v.row.eq (v.lift n).one (v.lift n)
  apply (bit_not (bit_and mem (bit_not eq))).congr
  intro z
  erw [listGroup_map,Subgroup.mem_map_iff_mem (pair (a z.1) (b z.1)).inj,not_and,not_not]
  rfl

theorem sameKernel {X : α → Type} [∀ i, Group (X i)]
    (f : ∀ i, X i →* (a i).G) (g : ∀ i, X i →* (b i).G)
    (s : ∀ i, List (X i)) (hs : ∀ i, listGroup (s i) = ⊤)
    (w : Ready Γ a) (v : Ready Γ b)
    (hf : Items Γ a (fun i => (s i).map (f i))) (hg : Items Γ b (fun i => (s i).map (g i))) :
    Num Γ (fun i => bit ((f i).ker = (g i).ker)) := by
  apply (bit_and (kernelLE f g s hs w v hf hg) (kernelLE g f s hs v w hg hf)).congr
  intro i
  exact congrArg bit (propext le_antisymm_iff.symm)

end GI.LogSquared.Wide.Wire.MatchPlay
end
