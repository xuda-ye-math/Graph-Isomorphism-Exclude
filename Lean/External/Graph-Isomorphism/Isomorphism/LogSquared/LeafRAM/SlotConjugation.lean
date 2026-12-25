module

public import Isomorphism.LogSquared.LeafRAM.SlotLetters
public import GIMachine.First.Image.Operations

@[expose] public section

/-! # Computing the letter permutation of one element by inner conjugation

The quotient is given by the two original lists. Conjugating the first list
provides the entire additional input for functorial alphabet recognition.
Uniqueness of the natural relabeling recovers the element itself.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4400
set_option exponentiation.threshold 4096

namespace GI.LogSquared.Wide.Wire.LeafPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay GI.LogSquared.Models
open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.LogSquared.CoreRAM
open GI.Vector.Affine.Frame.Chief
open GI.RAM.Quartic.Aligned.Common

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {k : ℕ}

open GI.RAM.First.Labels CoordinatePlay
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical
open GI.FiniteAlgebra GI.Vector.Affine
open GI.RAM.First.Quartic.Inflation.Affine
open GI.Vector.Coordinates.Decompose.Effective

open GI.FiniteAlgebra.Transport GI.Vector.Affine.Frame.Coordinate
open GI.Vector.Coordinates

open GI.RAM.First.Quartic.Inflation.Affine.ChiefScan

open GI.LogSquared.Alphabet GI.LogSquared.QuotientChief GI.Simple
namespace LetterRead

variable {m : ℕ} (c : GI.Cover (Fin m)) (g : c.group)

def inner : Arrow c c where
  F := {
    map := (MulAut.conj (c.project g)).toMonoidHom
    pairs := c.generators.map fun x => (x,g*x*g⁻¹)
    first := by simp [List.map_map,Function.comp_def]
    respects := by
      intro t ht
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ht
      change c.project g * c.project x * (c.project g)⁻¹ = c.project (g*x*g⁻¹)
      rw [map_mul,map_mul,map_inv]
  }
  bijective := (MulAut.conj (c.project g)).bijective

theorem actual (s : NaturalAlternating c.denote) :
    Seven.transport (inner c g) s = ((Seven.chosen c s).ident (c.project g)).val := by
  let M := Seven.chosen c s
  change M.induced M (inner c g).iso = (M.ident (c.project g)).val
  apply GI.Alternating.relabel_unique (by have := M.lower; omega)
  rw [NaturalModel.induced_eq]
  apply MulEquiv.ext
  intro t
  change M.ident (c.project g * M.ident.symm t * (c.project g)⁻¹) = _
  rw [map_mul,map_mul,map_inv,MulEquiv.apply_symm_apply]
  ext x
  simp [Equiv.altCongrHom_apply_coe]

variable {n : α → ℕ} (u : ∀ i, GI.Cover (Fin (n i))) (x : ∀ i, (u i).group)
    (h : Word Γ (fun i => QuotientChief.input (u i)))
    (hx : Scan.Table Γ (fun i => (x i).val))

include h hx

theorem presentation : Word Γ (fun i => (inner (u i) (x i)).F.input) := by
  have w := h
  unfold QuotientChief.input at w
  obtain ⟨size,w⟩ := readNat w
  obtain ⟨gens,_⟩ := GI.LogSquared.Explicit.Wire.readList w
  apply h.append
  apply h.append
  apply Word.congr (PermList.conjugates gens hx size)
  intro i
  simp [Morphism.encode,inner,List.map_map,Function.comp_def]

theorem tableWord [∀ i, IsSimpleGroup (u i).denote] [∀ i, Group.IsPerfect (u i).denote]
    (s : ∀ i, NaturalAlternating (u i).denote) :
    Word Γ (fun i => Alphabet.table
      (((Seven.chosen (u i) (s i)).ident ((u i).project (x i))).val)) := by
  apply Word.congr (Seven.fullTable (fun i => inner (u i) (x i)) (presentation u x h hx) s)
  intro i
  rw [actual]

omit h hx in
theorem convert {r : α → ℕ} {p : ∀ i, Perm (r i)}
    (w : Word Γ (fun i => Alphabet.table (p i))) :
    Num Γ r ∧ Scan.Table Γ p := by
  unfold Alphabet.table at w
  obtain ⟨size,w⟩ := readNat w
  refine ⟨size,Scan.table size (nat_num ?_)⟩
  apply Word.congr (Fields.read_word (w.liftFin r) (Num.finIndex Γ r))
  intro i
  rw [Fields.read_fields _ _ (by rw [List.length_ofFn]; exact i.2.isLt),List.getElem_ofFn]

end LetterRead

end GI.LogSquared.Wide.Wire.LeafPlay
end
