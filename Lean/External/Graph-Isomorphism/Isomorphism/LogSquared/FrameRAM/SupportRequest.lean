module

public import Isomorphism.LogSquared.FrameRAM.SupportGap

@[expose] public section

/-! # Expose the short residual request with the required join identity -/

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

variable {l : ∀ i, List (a i).v.P.I}

open Support

variable (J : ∀ i, Subgroup (a i).H) (s d w : ∀ i, List (J i))
    {k : α → ℕ} (span : SpanRead Γ a l k) (hk : ∀ i, k i = 4*(a i).z.t)
    (hs : ∀ i, listGroup (s i) = ⊤) (hd : ∀ i, listGroup (d i) = ((a i).projection (J i)).ker)
    (hw : ∀ i, (a i).nucleus (J i) ≤ listGroup (w i))
    (nw : ∀ i, (listGroup (w i)).Normal)
    (xs : PermList Γ (fun i => (s i).map ((a i).repr (J i))))
    (xd : PermList Γ (fun i => (d i).map ((a i).repr (J i))))
    (xw : PermList Γ (fun i => (w i).map ((a i).repr (J i))))

include span hk hs hd hw nw xs xd xw

theorem Entry.request (h : Entry Γ a l) :
    ∃ q : ∀ i, Request ((a i).names (J i)) ((a i).projection (J i)).ker (a i).z.t,
    ∃ seeds : ∀ i, Seeds (q i).group,
      (∀ i, listGroup (w i) ⊔ (q i).group = ⊤) ∧
      PermList Γ (fun i => (seeds i).entries.map (((a i).repr (J i)).comp (q i).group.subtype)) := by
  obtain ⟨r,xr,e,g⟩ := h.gap J s d w span hk hs hd hw nw xs xd xw
  let u := fun i => (a i).repr (J i)
  let _ : ∀ i, Finite (J i) := fun i => Finite.of_injective _ ((a i).repr_inj (J i))
  let q := fun i => (⟨listGroup (r i),g i⟩ :
    Request ((a i).names (J i)) ((a i).projection (J i)).ker (a i).z.t)
  let v := fun i => compressGenerators (r i)
  have eq : ∀ i, listGroup (v i) = (q i).group := fun i => listGroup_compressGenerators _
  have bound : ∀ i, 2^(asMembers (q i).group (v i) (eq i)).length ≤ Nat.card (q i).group := by
    intro i
    rw [asMembers,List.length_map,List.length_attach,← eq]
    exact compressWith_order groupMember_spec _
  let l' : ∀ i, Seeds (q i).group := fun i =>
    ⟨asMembers _ _ (eq i),asMembers_generated _ _ _,bound i⟩
  refine ⟨q,l',e,?_⟩
  have short : PermList Γ (fun i => (v i).map (u i)) :=
    Word.congr (xr.compressed h.degree) fun i => congrArg (Codec.permutation _).list.put
      (Window.compress_map (u i) ((a i).repr_inj (J i)) groupMember_spec groupMember_spec (r i))
  apply Word.congr short
  intro i
  simp only [l',asMembers,List.map_map]
  exact congrArg (Codec.permutation _).list.put
    (List.attach_map_val (l := v i) (f := ⇑(u i))).symm

end Node

end GI.LogSquared.FrameRAM
end
