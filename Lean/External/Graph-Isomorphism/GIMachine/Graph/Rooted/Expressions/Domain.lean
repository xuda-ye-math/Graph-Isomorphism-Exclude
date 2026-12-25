module

public import GIMachine.Graph.Rooted.Formula.Field
public import GIMachine.Graph.Rooted.Formula.Substitution
public import GIReduce.Graph.Rooted.Grid

@[expose] public section

/-!
# Bit formulas for masks and rectangular coordinates

One uniform expression supplies the mask on all natural indices. Rank and
selection use only bounded loops, including when the domain is empty or
the requested rank falls outside its range.
-/

namespace GI.Graph.Rooted

open GI.RAM.Formula

variable {α β : Type} {Γ : Context α} {Δ : Context β} {e : β → α}
variable {d : α → Domain} {i j n : α → ℕ}

structure Domain.Computable (Γ : Context α) (d : α → Domain) : Prop where
  bound : Num Γ (fun x => (d x).bound)
  bits : Num Γ.bind (fun z => (d z.1).mask z.2)

namespace Domain.Computable

theorem weaken (h : Domain.Computable Γ d) (u : Inclusion Γ Δ e) :
    Domain.Computable Δ (fun x => d (e x)) :=
  ⟨h.bound.weaken u, h.bits.weaken u.bind⟩

theorem lift (h : Domain.Computable Γ d) : Domain.Computable Γ.bind (fun z => d z.1) :=
  h.weaken (Inclusion.lift Γ)

theorem reindex (h : Domain.Computable Γ d) (r : β → α) :
    Domain.Computable (Γ.reindex r) (d ∘ r) :=
  h.weaken (e := r) ⟨fun k => k, fun _ _ => rfl⟩

theorem mask (h : Domain.Computable Γ d) (hi : Num Γ i) :
    Num Γ (fun x => (d x).mask (i x)) := h.bits.subst hi

theorem rank (h : Domain.Computable Γ d) (hi : Num Γ i) :
    Num Γ (fun x => (d x).rank (i x)) :=
  Num.sum' hi (Num.iteEq h.bits (Num.const _ 1) (Num.const _ 1) (Num.const _ 0))

theorem size (h : Domain.Computable Γ d) : Num Γ (fun x => (d x).size) :=
  h.rank h.bound

theorem select (h : Domain.Computable Γ d) (hi : Num Γ i) :
    Num Γ (fun x => (d x).select (i x)) := by
  have index := Num.index Γ
  have bit := Num.iteEq (h.lift.rank index) hi.lift index (Num.const _ 0)
  exact Num.sum' h.bound (Num.iteEq h.bits (Num.const _ 1) bit (Num.const _ 0))

end Domain.Computable

theorem cell_num (hn : Num Γ n) (hi : Num Γ i) (hj : Num Γ j) :
    Num Γ (fun x => cell (n x) (i x) (j x)) := hj.add (hn.mul hi)

theorem row_num (hn : Num Γ n) (hi : Num Γ i) :
    Num Γ (fun x => row (n x) (i x)) := by
  have index := Num.index Γ
  have below := Num.iteLt hi.lift (hn.lift.mul index) (Num.const _ 0) index
  have upper := hn.lift.mul (index.add (Num.const _ 1))
  exact Num.sum' hn (Num.iteLt hi.lift upper below (Num.const _ 0))

theorem col_num (hn : Num Γ n) (hi : Num Γ i) :
    Num Γ (fun x => col (n x) (i x)) := hi.sub (hn.mul (row_num hn hi))

end GI.Graph.Rooted
