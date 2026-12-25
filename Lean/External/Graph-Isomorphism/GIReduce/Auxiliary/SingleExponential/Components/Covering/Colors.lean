module

public import GIReduce.Auxiliary.SingleExponential.Components.Covering.Deck
public import GIReduce.Table.Entries

@[expose] public section

/-!
# Color tables on a cover

All rows are cosets of the same subgroup. Conjugating its short
generator list gives the exact stabilizer at any source row.
The product of two representatives supplies the transporter.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Covering.Deck

variable {G : Type} [Group G] (D : Deck G) (x y : D.Index → ℕ)

def shrink := compressGenerators D.gens

def atRow (i : D.Index) := D.shrink.map (MulAut.conj (D.rep i)⁻¹).toMonoidHom

def cell (i j : D.Index) : Tables.Answer G :=
  if x i = y j then some ⟨D.atRow i,(D.rep i)⁻¹ * D.rep j⟩ else none

theorem row (i : D.Index) (g : G) :
    g ∈ listGroup (D.atRow i) ↔ D.rep i * g * (D.rep i)⁻¹ ∈ D.J := by
  rw [atRow,listGroup_map,shrink,compressGenerators,listGroup_compressWith groupMember_spec,
    D.generated]
  constructor
  · rintro ⟨a,ha,rfl⟩
    change D.rep i * ((D.rep i)⁻¹ * a * (D.rep i)⁻¹⁻¹) * (D.rep i)⁻¹ ∈ D.J
    simp only [inv_inv,mul_assoc,mul_inv_cancel_left,mul_inv_cancel,mul_one]
    exact ha
  · intro h
    exact ⟨_,h,show (D.rep i)⁻¹ * (D.rep i * g * (D.rep i)⁻¹) * (D.rep i)⁻¹⁻¹ = g by
      simp only [inv_inv,mul_assoc,inv_mul_cancel,mul_one,inv_mul_cancel_left]⟩

theorem cell_exact :
    Tables.entries (D.cell x y) = stringTable D.action x y := by
  funext i j
  ext g
  rw [Tables.entries,cell,stringTable]
  split
  · rename_i e
    change g ∈ RightSet (listGroup (D.atRow i)) ((D.rep i)⁻¹ * D.rep j) ↔
      D.action.act i g = j ∧ x i = y j
    rw [and_iff_left e,mem_rightSet,D.row,D.move_iff]
    simp only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel,mul_one]
  · exact iff_of_false id (fun h => ‹x i ≠ y j› h.2)

def colors : Tables.Input G where
  rows := D.size
  action := D.action
  cell := D.cell x y
  compatible := (D.cell_exact x y).symm ▸ stringTable_compatible D.action x y

theorem solutions :
    (D.colors x y).solutions = {g | ∀ i, y (D.action.act i g) = x i} := by
  rw [Tables.Input.solutions,colors,D.cell_exact]
  ext g
  rw [stringTable_iff]
  exact forall_congr' fun _ => eq_comm

theorem short {s : ℕ} (π : G →* Equiv.Perm (Fin s)) (hi : Function.Injective π)
    (i j : D.Index) (b : GeneratorCoset G) (h : (D.colors x y).cell i j = some b) :
    b.generators.length ≤ (s+1)^2 := by
  change D.cell x y i j = _ at h
  unfold cell at h
  split at h
  · obtain rfl := Option.some.inj h
    let : Finite G := Finite.of_injective π hi
    change (D.atRow i).length ≤ _
    rw [atRow,List.length_map]
    have e := compressWith_length π hi groupMember_spec D.gens
    rw [Nat.card_fin,← pow_two] at e
    exact e.trans (Nat.pow_le_pow_left (Nat.le_succ _) _)
  contradiction

end GI.Auxiliary.SingleExponential.Components.Covering.Deck
