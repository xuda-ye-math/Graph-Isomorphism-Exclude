module

public import GIE.Backend.Simultaneous
public import GIMachine.Auxiliary.SingleExponential.Central.Problem

@[expose] public section

/-! # Recovering a second, possibly nonfaithful, permutation from the first -/

noncomputable section
namespace GIE

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.Quartic GI.RAM.Auxiliary.SingleExponential

variable {α : Type} {Γ : Context α} {G : α → Type} {v u t : α → ℕ}
  [∀ i, Group (G i)] [∀ i, DecidableEq (G i)] {D : ∀ i, Acting (G i) (v i) (t i)}
  {ρ : ∀ i, G i →* Equiv.Perm (Fin (u i))}

theorem mapped_entry {A : α → Type} (l : ∀ i, List (A i))
    (f : ∀ i, A i → Equiv.Perm (Fin (u i)))
    (hl : PermList Γ (fun i => (l i).map (f i))) (hu : Num Γ u) :
    Scan.Table (Γ.bindFin fun i => (l i).length) (fun z => f z.1 ((l z.1).get z.2)) := by
  let k i := (l i).length
  have h := (hl.liftFin k).get (hu.liftFin k)
    (i := fun z => Fin.cast (List.length_map (f z.1)).symm z.2) (Num.finIndex Γ k)
  exact Word.congr h fun z => by simp

abbrev Acting.second {G : Type} [Group G] [DecidableEq G] {v u t : ℕ} (D : Acting G v t)
    (ρ : G →* Equiv.Perm (Fin u)) : Evaluate.Model where
  v := Lifts.view D.embedding D.faithful
  tag g := (Codec.permutation u).put (ρ g)
  cap := (u+1)^2
  bound _ := Tables.Size.permutation le_rfl _

theorem second_table (h : Present Γ D) (hu : Num Γ u)
    (hr : PermList Γ (fun i => (D i).gens.map (ρ i)))
    (a : ∀ i, G i) (ha : Scan.Table Γ (fun i => (D i).embedding (a i))) :
    Scan.Table Γ (fun i => ρ i (a i)) := by
  let M := fun i => (D i).second (ρ i)
  have o : Evaluate.Operations Γ M := by
    have w := hu.add (Num.const Γ 1)
    refine ⟨h.degree,(w.mul w).congr (fun i => (pow_two _).symm),?_,?_,?_⟩
    · exact Word.congr (Scan.Table.identity hu) fun i => by
        change _ = (Codec.permutation _).put (ρ i 1)
        rw [map_one]
    · intro β Δ e r he g b hg hb
      have a : Scan.Table Δ (fun i => ρ (e i) (g i)) := hg
      have c : Scan.Table Δ (fun i => ρ (e i) (b i)) := hb
      apply Word.congr (a.mul c (hu.pull e r he))
      intro i
      exact congrArg (Codec.permutation _).put (map_mul (ρ (e i)) _ _).symm
    · intro β Δ e r he g hg
      have a : Scan.Table Δ (fun i => ρ (e i) (g i)) := hg
      apply Word.congr (a.inv (hu.pull e r he))
      intro i
      exact congrArg (Codec.permutation _).put (map_inv (ρ (e i)) _).symm
  have tg : Evaluate.Tagged Γ M (fun i => (D i).gens) := by
    constructor
    · exact Word.congr h.perms fun i => by simp [M,Acting.second,Lifts.view_act]; rfl
    · have z := Evaluate.tags_map (M := M) (fun i => (D i).gens) (fun _ => id) h.count
        (mapped_entry (fun i => (D i).gens) (fun i => ρ i) hr hu)
      exact z.congr fun i => by erw [List.map_id]
  exact Evaluate.evaluate o tg (fun i => (D i).generated) a
    (Word.congr ha fun i => by simp [M,Acting.second,Lifts.view_act]; rfl)

end GIE
