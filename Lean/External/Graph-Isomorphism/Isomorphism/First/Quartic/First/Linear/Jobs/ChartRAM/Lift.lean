module

public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Clip
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Restriction

@[expose] public section

/-!
# The numbered chart kernel and row tests

A label on the packet is one plus its first occurrence. Every copy
of that label therefore receives the same decision bit. The kernel
uses the given root order, including multiplicities.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Abelian.Preliminary GI.Service

variable {α β : Type} {Γ : Context α} {X : α → Query}


namespace Query

variable (q : Query)

abbrev kernelAction := (q.C.view.restrict q.C.top.ker).ρ.toPerm
abbrev code (i : q.I) := slot q.C (some i)

theorem kernel_map : q.C.kernel.map q.kernelAction = q.roots :=
  (List.map_map (l := q.C.kernel) (f := q.C.top.ker.subtype) (g := q.cover)).symm.trans
    (congrArg (List.map q.cover) (liftList_map _ _ q.C.generated.le))

theorem code_injective : Function.Injective q.code :=
  fun _ _ h => Option.some.inj (slot_injective q.C h)

end Query

namespace Data

variable (h : Data Γ X)

include h

theorem liftFin (n : α → ℕ) : Data (Γ.bindFin n) (fun z => X z.1) :=
  ⟨h.measure.liftFin n,h.header.liftFin n,h.indices.liftFin n,h.owners.liftFin n,
    h.rows.liftFin n,h.roots.liftFin n,h.invisible.liftFin n,h.first.liftFin n,h.second.liftFin n⟩

theorem reindex (e : β → α) : Data (Γ.reindex e) (fun z => X (e z)) :=
  ⟨h.measure.reindex e,h.header.reindex e,h.indices.reindex e,h.owners.reindex e,
    h.rows.reindex e,h.roots.reindex e,h.invisible.reindex e,h.first.reindex e,h.second.reindex e⟩

theorem kernel : PermList Γ (fun a => (X a).C.kernel.map (X a).kernelAction) :=
  h.roots.congr fun a => congrArg (Codec.permutation _).list.put (X a).kernel_map.symm

theorem row_index :
    Num (Γ.bindFin fun a => (X a).C.rows.length)
      (fun z => (X z.1).code ((X z.1).C.rows.get z.2)) := by
  let n := fun a => (X a).C.rows.length
  let i := fun z : Σ a, Fin (n a) => z.2.cast (List.length_map (X z.1).code).symm
  apply (Restrict.get_num (xs := fun z => (X z.1).indices) (h.indices.liftFin n)
    (i := i) (Num.finIndex Γ n)).congr
  intro z
  simp [i,Query.indices,Query.code]

theorem singleton (i : ∀ a, (X a).I) (hi : Num Γ (fun a => (X a).code (i a))) :
    Word Γ (fun a => (X a).C.rows.map (Direct.singleton (i a))) := by
  let n := fun a => (X a).C.rows.length
  have hz := Word.iteEq h.row_index (hi.liftFin n) (Word.bit _ true) (Word.bit _ false)
  have hf : Word (Γ.bindFin n)
      (fun z => [Direct.singleton (i z.1) ((X z.1).C.rows.get z.2)]) := by
    apply hz.congr
    intro z
    simp only [(X z.1).code_injective.eq_iff,Direct.singleton]
    split <;> simp_all only [decide_true,decide_false]
  apply (Restrict.flatMap_word (l := fun a => (X a).C.rows)
    (f := fun a j => [Direct.singleton (i a) j]) h.rowCount hf).congr
  intro a
  induction (X a).C.rows with
  | nil => rfl
  | cons j l ih => rw [List.flatMap_cons,List.map_cons,ih]; rfl

end Data
end GI.Quartic.Large.Linear.Jobs.ChartRAM

