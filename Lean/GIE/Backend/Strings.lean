module

public import GIE.Backend.Simultaneous
public import GIE.Arrays.Basic
public import GIE.Machine.Relocate

@[expose] public section

/-! # Explicit string transport on an auxiliary action -/

noncomputable section
namespace GIE.Backend

open GI GI.FiniteAlgebra.Transport GI.RAM.First.Quartic.Inflation

open GI.LogSquared GIE.Machine

theorem array_eq {n : ℕ} (x : Fin n → Bits) :
    ((GI.Auxiliary.SingleExponential.Coloring.bit.list).vector n).put x = Arrays.code x := by
  have q (w : Bits) : w.flatMap GI.Auxiliary.SingleExponential.Coloring.bit.put = w := by
    induction w with
    | nil => rfl
    | cons b t ih => exact congrArg (b :: ·) ih
  rw [GI.RAM.First.Matrix.vector_bits]
  simp only [Arrays.code,Wire.records,Codec.list,List.length_ofFn,Function.comp_def,id_eq,
    GI.RAM.First.Labels.frame,q]
  rw [List.flatMap_def,List.map_ofFn]
  rfl

variable {G : Type} [Group G] {v t n : ℕ} (D : Acting G v t)

theorem before_strings (ρ : G →* Equiv.Perm (Fin n)) (x y : Fin n → Bits) :
    (D.strings (RightAction.ofPerm ρ) x y).question.before =
    D.header ++ ([true,true] ++ Codec.nat.put n ++ (Codec.permutation n).list.put
      (D.gens.map ρ) ++ Arrays.code x ++ Arrays.code y) := by
  change Explicit.input t D.cover (Explicit.Request.strings _ _ _ _) = _
  simp only [Explicit.input,Explicit.body,Explicit.images,D.cover_gens,D.image_list,
    RightAction.toPerm_ofPerm,Acting.header,List.append_assoc,array_eq]
  rfl

variable {ι : Type*} {H : ι → Type} [∀ i, Group (H i)] {m d b : ι → ℕ} {s : ι → Bits}
open GI.RAM GI.RAM.Formula GI.RAM.First.Image

theorem Tables.strings {l k : ℕ} (S : Tables l) (A : ∀ i, Acting (H i) (m i) (d i))
    (ρ : ∀ i, H i →* Equiv.Perm (Fin (b i))) (x y : ∀ i, Fin (b i) → Bits)
    (write : ∀ {α : Type} {Γ : Context α} (e : α → ι), Word Γ (fun i => s (e i)) →
      Present Γ (fun i => A (e i)) ∧ Num Γ (fun i => b (e i)) ∧
      PermList Γ (fun i => (A (e i)).gens.map (ρ (e i))) ∧
      Arrays.View Γ (fun i => x (e i)) ∧ Arrays.View Γ (fun i => y (e i))) :
    Routine k d s (fun i => Solvable.reply (A i).embedding
      ((((A i).strings (RightAction.ofPerm (ρ i)) (x i) (y i)).result S).answer)) := by
  let q i := (A i).strings (RightAction.ofPerm (ρ i)) (x i) (y i)
  apply ((S.dispatch q le_rfl).reserve k).pre
  intro α Γ e w
  obtain ⟨h,r,p,a,c⟩ := write e w
  have f := Acting.header_word (fun i => A (e i)) h.param h.degree h.perms
  exact (f.append (((((Word.const _ [true,true]).append r.put).append p).append a).append c)).congr
    fun i => (before_strings _ _ _ _).symm

end GIE.Backend
