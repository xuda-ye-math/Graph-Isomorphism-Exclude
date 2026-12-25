module

public import Isomorphism.LogSquared.QuotientRAM.Representatives

@[expose] public section

/-! # Choosing transporters and retaining the entire point stabilizer -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.QuotientChief
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical

variable {m : ℕ} (c : Cover (Fin m))

namespace Calculus
open GI.Sift

def hits (s : List (Perm m)) (x y : Fin m) :=
  (representatives s x).filter (fun g => decide ((g x).val = y.val))

theorem hit (s : List (Perm m)) (x y : Fin m) (g : Perm m) :
    g ∈ hits s x y ↔ g ∈ representatives s x ∧ g x = y := by
  simp only [hits,List.mem_filter,decide_eq_true_eq,Fin.val_inj]

theorem transports (s : List (Perm m)) (x y : Fin m) (g : Perm m) :
    g ∈ listGroup s ∧ g x = y ↔
      ∃ r ∈ hits s x y, r⁻¹ * g ∈ listGroup (compressGenerators (fixed s [x])) := by
  obtain ⟨_,inside,all⟩ := covers s x
  constructor
  · rintro ⟨hg,e⟩
    obtain ⟨r,hr,w⟩ := all g hg
    refine ⟨r,(hit s x y r).mpr ⟨hr,w.trans e⟩,?_⟩
    rw [listGroup_compressGenerators,fixed_iff]
    exact ⟨(listGroup s).mul_mem ((listGroup s).inv_mem (inside r hr)) hg,
      by simp [Equiv.Perm.mul_apply,← w]⟩
  · rintro ⟨r,hr,h⟩
    obtain ⟨hr,eq⟩ := (hit s x y r).mp hr
    rw [listGroup_compressGenerators,fixed_iff] at h
    have h' := (listGroup s).mul_mem (inside r hr) h.1
    have w := congrArg r (h.2 x (by simp))
    rw [mul_inv_cancel_left] at h'
    exact ⟨h',(r.apply_symm_apply (g x)).symm.trans (w.trans eq)⟩

variable {α : Type} {Γ : Context α} {n : α → ℕ}
    {s : ∀ i, List (Perm (n i))} (hn : Num Γ n) (hs : PermList Γ s)

include hn hs

theorem select (x y : ∀ i, Fin (n i)) (hx : Num Γ (fun i => (x i).val))
    (hy : Num Γ (fun i => (y i).val)) :
    PermList Γ (fun i => (s i).filter fun g => decide ((g (x i)).val = (y i).val)) := by
  let k := fun i => (s i).length
  have h := hs.entries hn
  refine Atom.Pointwise.select (l := s) (fun i g => decide ((g (x i)).val = (y i).val))
    (fun i => (Codec.permutation (n i)).put) hs.count ?_ h
  apply ((h.apply (j := fun z => x z.1) (hx.liftFin k)).iteEq (hy.liftFin k)
    (Num.const _ 1) (Num.const _ 0)).congr
  intro z
  simp only [decide_eq_true_eq]

end Calculus

end GI.LogSquared.QuotientChief
end
