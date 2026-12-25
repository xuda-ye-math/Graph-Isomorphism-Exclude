module

public import Isomorphism.LogSquared.ModelRAM.Tags
public import GIMachine.First.Affine.Single.Letters.Sign

@[expose] public section

/-! # A permutation ordering for the determinant expansion -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Classical.Twist.Data (tuples tuples_all tuples_size)
open GI.RAM.First.Quartic.LabelScheme (bit_eq_num bit_forall bit_exists)

variable {m : ℕ}

def functions (k : ℕ) := tuples (List.finRange k) k

def distinct (f : Fin m → Fin m) := decide (∀ i j, f i = f j → i = j)

theorem distinct_iff (f : Fin m → Fin m) : distinct f = true ↔ Function.Injective f :=
  decide_eq_true_iff

def bijections (k : ℕ) := (functions k).filter distinct

theorem functions_unique (k : ℕ) : (functions k).Nodup := by
  have h : Function.Bijective (functions k).get := by
    apply (Fintype.bijective_iff_surjective_and_card _).mpr
    constructor
    · intro f
      exact List.mem_iff_get.mp (tuples_all List.mem_finRange k f)
    · simp only [functions,tuples_size,List.length_finRange,Fintype.card_fin,
        Fintype.card_fun]
  exact List.nodup_iff_injective_get.mpr h.1

def permAt (j : Fin (bijections m).length) : Equiv.Perm (Fin m) :=
  Equiv.ofBijective ((bijections m).get j)
    (Finite.injective_iff_bijective.mp ((distinct_iff _).mp
      (List.mem_filter.mp ((bijections m).get_mem j)).2))

def numbering (k : ℕ) : Fin (bijections k).length ≃ Equiv.Perm (Fin k) := by
  apply Equiv.ofBijective permAt
  constructor
  · intro i j h
    exact ((functions_unique k).filter distinct).get_inj_iff.mp
      (congrArg (fun f : Equiv.Perm (Fin k) => ⇑f) h)
  · intro f
    have hf : ⇑f ∈ bijections k :=
      List.mem_filter.mpr ⟨tuples_all List.mem_finRange k f,(distinct_iff _).mpr f.injective⟩
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hf
    exact ⟨i,Equiv.ext (congrFun hi)⟩

end GI.LogSquared.Wide.Wire.ModelPlay
end
