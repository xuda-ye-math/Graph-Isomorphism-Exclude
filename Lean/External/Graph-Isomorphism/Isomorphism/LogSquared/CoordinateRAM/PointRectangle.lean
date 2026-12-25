module

public import Isomorphism.LogSquared.CoordinateRAM.PointCoupleOptional

@[expose] public section

/-! # Two projected lists give the exact rectangle in the product action -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead GI.RAM.QuarticProjection
open GI.LogSquared.Positions.Mixed

namespace PrefixRead

variable {G K : α → Type} [∀ i, Group (G i)] [∀ i, Group (K i)]
    {n : α → ℕ} (U : ∀ i, (G i × K i) →* Perm (n i))
    (s : ∀ i, List (G i)) (w : ∀ i, G i)

abbrev leftAct {A B : Type} [Group A] [Group B] {m : ℕ} (u : (A × B) →* Perm m) :=
  u.comp (MonoidHom.inl A B)

abbrev rightAct {A B : Type} [Group A] [Group B] {m : ℕ} (u : (A × B) →* Perm m) :=
  u.comp (MonoidHom.inr A B)

theorem rectangleSome (b : ∀ i, GeneratorCoset (K i)) (hn : Num Γ n)
    (hs : PermList Γ (fun i => (s i).map (leftAct (U i))))
    (hw : Scan.Table Γ (fun i => leftAct (U i) (w i)))
    (hb : Word Γ (fun i => Pullback.coset (rightAct (U i)) (b i))) :
    Word Γ (fun i => Solvable.reply (U i) (Prefix.rectangle (s i) (w i) (some (b i)))) := by
  obtain ⟨g,r⟩ := Pullback.parts (fun i => rightAct (U i)) b hn hb
  have t := (hs.conjugates hw hn).append g
  have e : PermList Γ (fun i => (productGenerators ((s i).map (MulAut.conj (w i)))
      (b i).generators).map (U i)) := by
    apply Word.congr t
    intro i
    apply congrArg (Codec.permutation _).list.put
    simp only [productGenerators,List.map_append,List.map_map]
    refine congrArg₂ List.append (List.map_congr_left fun a _ => ?_) rfl
    change leftAct (U i) (w i) * leftAct (U i) a * (leftAct (U i) (w i))⁻¹ =
      leftAct (U i) (w i * a * (w i)⁻¹)
    rw [map_mul,map_mul,map_inv]
  have v : Scan.Table Γ (fun i => U i (w i,(b i).rep)) := by
    apply Word.congr (hw.mul r hn)
    intro i
    apply congrArg (Codec.permutation _).put
    change U i (w i,1) * U i (1,(b i).rep) = _
    rw [← map_mul,Prod.mk_mul_mk,mul_one,one_mul]
  exact (Word.bit Γ true).append (Word.append e v)

end PrefixRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
