module

public import Isomorphism.LogSquared.FrameRAM.KernelLabel

@[expose] public section

/-! # Compute the supported subgroup with only label identity and mask tests -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

variable (v : Node) (J : Subgroup v.H) (l : List v.v.P.I) (s : List J)
    (B : Finset v.v.P.I)

def block := SmallMeet.chain (fun j => v.outside J B (l.get j)) s (2^v.z.M) l.length

theorem block_eq (full : ∀ i, i ∈ l) (hs : listGroup s = (v.projection J).ker) :
    listGroup (v.block J l s B) = supported (v.projection J) (v.symbols J) B := by
  have _ := Finite.of_injective _ (v.repr_inj J)
  ext g
  rw [block,SmallMeet.all _ _ _ (fun j => v.outside_index J B (l.get j)),hs,
    MonoidHom.mem_ker,supported_iff]
  apply and_congr_right
  intro _
  simp only [outside_mem]
  constructor
  · intro h x hx
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (full x)
    exact h j hx
  exact fun h j => h (l.get j)

section
variable {l : ∀ i, List (a i).v.P.I} (J : ∀ i, Subgroup (a i).H)
    (s : ∀ i, List (J i)) (B : ∀ i, Finset (a i).v.P.I)

def Mask (Γ : Formula.Context α) (a : α → Node) (l : ∀ i, List (a i).v.P.I)
    (B : ∀ i, Finset (a i).v.P.I) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ j : ∀ i, Fin (l (e i)).length, Num Δ (fun i => (j i).val) →
      Num Δ (fun i => bit ((l (e i)).get (j i) ∈ B (e i)))

theorem Entry.blockList (h : Entry Γ a l) (hb : Mask Γ a l B)
    (hs : PermList Γ (fun i => (s i).map ((a i).repr (J i)))) :
    PermList Γ (fun i => ((a i).block (J i) (l i) (s i) (B i)).map ((a i).repr (J i))) := by
  apply SmallMeet.run _ (fun i => (a i).repr_inj (J i)) h.degree s h.cap hs
    (fun i j => (a i).outside (J i) (B i) ((l i).get j)) h.count
    (fun i j => (a i).outside_index _ _ _)
  intro β Δ e inc j hj g hg
  have b := hb inc j hj
  have ok := h.idle inc (fun i => (g i).val) j hg hj
  apply (bit_not (bit_and (bit_not b) (bit_not ok))).congr
  intro i
  exact congrArg bit (propext (by simp only [outside_mem];tauto))
end

end Node

end GI.LogSquared.FrameRAM
end
