module

public import GIMachine.First.Affine.Single.Interface
public import GIMachine.Graph.Rooted.Formula.Vector

@[expose] public section

/-!
# Concatenating marked actions

A left point keeps its local number. A right point has its position
shifted by the left degree. Parent numbers instead use the number of
left clusters, and active bits need no offset at all.
-/

namespace GI.RAM.First.Affine.Single

open Formula GI.Tables.Label GI.Tables.Label.Marking.Join

variable {α : Type} {Γ : Context α} {n m d : α → ℕ}

theorem joined (hn : Num Γ n) (hm : Num Γ m) (hd : Num Γ d)
    {f : ∀ i, Fin (n i) → ℕ} {g : ∀ i, Fin (m i) → ℕ}
    (hf : Num (Γ.bindFin n) (fun j => f j.1 j.2))
    (hg : Num (Γ.bindFin m) (fun j => g j.1 j.2))
    (u : ∀ i, Fin (n i + m i) → ℕ)
    (hl : ∀ i j, u i (left (m i) j) = f i j)
    (hr : ∀ i j, u i (right (n i) j) = d i + g i j) :
    Num (Γ.bindFin fun i => n i + m i) (fun j => u j.1 j.2) := by
  let k := fun i => n i + m i
  have index := Num.finIndex Γ k
  have size := hn.liftFin k
  have l := ((Word.vector hn (f := f) hf).liftFin k).field (index.add (Num.const _ 1))
  have r := ((Word.vector hm (f := g) hg).liftFin k).field
    ((index.sub size).add (Num.const _ 1))
  apply (index.iteLt size l ((hd.liftFin k).add r)).congr
  rintro ⟨i,j⟩
  rcases Marking.Join.cases j with ⟨t,rfl⟩|⟨t,rfl⟩
  · rw [ite_eq_left (show (left (m i) t).val < n i from t.isLt),hl]
    exact field_vector _ t
  · rw [ite_eq_right (show ¬(right (n i) t).val < n i from
      Nat.not_lt.mpr (Nat.le_add_right _ _)),hr]
    simp only [right,finSumFinEquiv_apply_right,Fin.val_natAdd,Nat.add_sub_cancel_left,
      field_vector]

variable {G : α → Type} [∀ i, Group (G i)] {M N : ∀ i, Marking (G i)} {g : ∀ i, G i}

theorem Marked.join (h : Marked Γ M g) (k : Marked Γ N g) :
    Marked Γ (fun i => (M i).join (N i)) g := by
  refine ⟨h.n.add k.n,h.m.add k.m,?_,?_,?_⟩
  · exact joined h.n k.n h.m (f := fun i j => ((M i).layer.parent j).val)
      (g := fun i j => ((N i).layer.parent j).val) h.parent k.parent
      (fun i j => (Marking.Join.parent (M i) (N i) j).val)
      (fun i j => by rw [parent_left]; rfl)
      (fun i j => by rw [parent_right]; rfl)
  · exact joined h.n k.n (Num.const Γ 0)
      (f := fun i j => Image.bit (j ∈ (M i).active))
      (g := fun i j => Image.bit (j ∈ (N i).active)) h.active k.active
      (fun i j => Image.bit (j ∈ ((M i).join (N i)).active))
      (fun i j => by rw [Marking.mem_left])
      (fun i j => by rw [Marking.mem_right,zero_add])
  · exact joined h.n k.n h.n
      (f := fun i j => ((M i).points.toPerm (g i) j).val)
      (g := fun i j => ((N i).points.toPerm (g i) j).val) h.move k.move
      (fun i j => ((action (M i).points (N i).points).act j (g i)⁻¹).val)
      (fun i j => by rw [act_left]; rfl)
      (fun i j => by rw [act_right]; rfl)

end GI.RAM.First.Affine.Single
