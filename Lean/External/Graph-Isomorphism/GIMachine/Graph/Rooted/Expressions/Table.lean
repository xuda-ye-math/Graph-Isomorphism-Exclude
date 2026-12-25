module

public import GIMachine.Graph.Rooted.Expressions.Domain
public import GIReduce.Graph.Rooted.Coordinates

@[expose] public section

/-!
# Expressions for generator tables

Both coordinates of a table lookup can vary independently over the
instances. The same substitution principle transports ordered pairs.
-/

namespace GI.Graph.Rooted

open GI.RAM.Formula

variable {α β : Type} {Γ : Context α} {Δ : Context β} {e : β → α}
variable {t : α → Table} {i j n : α → ℕ} {u : α → ℕ → ℕ}

structure Table.Computable (Γ : Context α) (t : α → Table) : Prop where
  count : Num Γ (fun x => (t x).count)
  entries : Num Γ.bind.bind (fun z => (t z.1.1).image z.1.2 z.2)

namespace Table.Computable

theorem weaken (h : Table.Computable Γ t) (v : Inclusion Γ Δ e) :
    Table.Computable Δ (fun x => t (e x)) :=
  ⟨h.count.weaken v, h.entries.weaken v.bind.bind⟩

theorem lift (h : Table.Computable Γ t) : Table.Computable Γ.bind (fun z => t z.1) :=
  h.weaken (Inclusion.lift Γ)

theorem reindex (h : Table.Computable Γ t) (r : β → α) :
    Table.Computable (Γ.reindex r) (t ∘ r) :=
  h.weaken (e := r) ⟨fun k => k, fun _ _ => rfl⟩

theorem image (h : Table.Computable Γ t) (hi : Num Γ i) (hj : Num Γ j) :
    Num Γ (fun x => (t x).image (i x) (j x)) := h.entries.subst₂ hi hj

theorem row (h : Table.Computable Γ t) (hi : Num Γ i) :
    Num Γ.bind (fun z => (t z.1).image (i z.1) z.2) :=
  h.lift.image hi.lift (Num.index Γ)

end Table.Computable

theorem pairImage_num (hn : Num Γ n) (hu : Num Γ.bind (fun z => u z.1 z.2)) (hi : Num Γ i) :
    Num Γ (fun x => pairImage (n x) (u x) (i x)) :=
  cell_num hn (hu.subst (row_num hn hi)) (hu.subst (col_num hn hi))

end GI.Graph.Rooted
