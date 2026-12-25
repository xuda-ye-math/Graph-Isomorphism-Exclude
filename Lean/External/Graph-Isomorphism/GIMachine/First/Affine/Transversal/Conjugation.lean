module

public import GIMachine.First.Affine.Transversal.Lifts

@[expose] public section

/-!
# The conjugation table on the numbered lifts

Forward permutation entries are obtained from the inverse element in
the right action. Thus for a generator g the lookup uses g r g⁻¹.
Quotient equality identifies a unique position of the lift list.
-/

namespace GI.RAM.First.Affine.Transversal

open Formula Image GI.Tables

namespace Job

variable (z : Job) (g : z.H) (i j : z.L.Index)

theorem target_code :
    (z.L.code (z.conj.toPerm g i)).val = QuotientGroup.mk' z.B (g * z.reps.get i * g⁻¹) := by
  let := z.A.membership z.S
  rw [RightAction.toPerm_apply]
  change (z.L.code (z.L.conjugate i g⁻¹)).val = _
  rw [Fixed.Transversal.conjugate_code, map_inv, inv_inv, map_mul, map_mul, map_inv]
  rfl

theorem target_iff :
    z.same (g * z.reps.get i * g⁻¹) (z.reps.get j) ↔ z.conj.toPerm g i = j := by
  rw [same, ← z.target_code]
  exact ⟨fun h => z.L.injective (Subtype.ext h), fun h => congrArg (fun k =>
    (z.L.code k).val) h⟩

end Job

variable {α : Type} {Γ : Context α} {z : α → Job}
    {g : ∀ a, (z a).H} {i : ∀ a, (z a).L.Index}

theorem conjugation_entry (h : Data Γ z)
    (hg : Scan.Table Γ (fun a => (z a).v (g a))) (hi : Num Γ (fun a => (i a).val)) :
    Num Γ (fun a => ((z a).conj.toPerm (g a) (i a)).val) := by
  let m := fun a => (z a).reps.length
  let t := fun a => g a * (z a).reps.get (i a) * (g a)⁻¹
  let p := fun a (j : Fin (m a)) => (z a).same (t a) ((z a).reps.get j)
  have l := lifts h
  have r := (entry h l (i := i) hi).left
  have ht : Scan.Table Γ (fun a => (z a).v (t a)) := by
    apply Word.congr ((hg.mul r h.size).mul (hg.inv h.size) h.size)
    intro a
    simp only [t, map_mul, map_inv]
    rfl
  have tests := same_num (Γ := Γ.bindFin m) (z := fun b => z b.1)
    (g := fun b => t b.1) (t := fun b => (z b.1).reps.get b.2)
    (h.liftFin m) (ht.liftFin m) (entries h l).left
  exact firstFin (p := p) (count l) tests (fun a => (z a).conj.toPerm (g a) (i a))
    (fun a => ((z a).target_iff _ _ _).mpr rfl)
    (fun a j he hp => he.ne' (congrArg Fin.val (((z a).target_iff _ _ j).mp hp)))

theorem conjugation_table (h : Data Γ z) (hg : Scan.Table Γ (fun a => (z a).v (g a))) :
    Scan.Table Γ (fun a => (z a).conj.toPerm (g a)) := by
  let m := fun a => (z a).reps.length
  exact Scan.table (count (lifts h))
    (conjugation_entry (Γ := Γ.bindFin m) (z := fun b => z b.1)
      (g := fun b => g b.1) (i := Sigma.snd) (h.liftFin m)
      (hg.liftFin m) (Num.finIndex Γ m))

theorem conjugation (h : Data Γ z) :
    Scan.Batch Γ (fun a =>
      (z a).gens.map ((z a).v.prod (z a).conj.toPerm)) := by
  let m := fun a => (z a).gens.length
  apply paired (fun a => (z a).conj) h _ (count (lifts h))
  exact Atom.Probe.mapTables (l := fun a => (z a).gens) (fun a => (z a).conj.toPerm)
    (count h.ambient) (conjugation_table (Γ := Γ.bindFin m) (z := fun b => z b.1)
      (g := fun b => (z b.1).gens.get b.2) (h.liftFin m) (entries h h.ambient).left)

end GI.RAM.First.Affine.Transversal
