module

public import GITheory.Vector.Selection.LayerWeight
public import GIReduce.Table.Block.Build

@[expose] public section

/-!
# Flattening a primitive hierarchy into selectable parents

The output consists solely of original labels, the parent actions and
their original stabilizers. Later calls can select using any active set.
No recognition of the primitive images is required.
-/

namespace GI.Selection

open GI.Tables.Subset

variable {G X : Type} [Group G] [DecidableEq X] {ρ : RightAction G X}

open GI.Tables

variable {n d D : ℕ} {α : RightAction G (Fin n)}

structure Fragment (ρ : RightAction G X) (d D n : ℕ) (α : RightAction G (Fin n))
    (a : Labels ρ α) where
  sites : List (Site ρ)
  closed : Closed sites
  price : ∀ v ∈ sites, Priced d D v
  weight_le : weight sites ≤ 2*n
  ready : ∀ E b, (∀ i, (E ∩ a.cell i).card ≤ b) → b < (E ∩ a.total).card →
    ∃ v ∈ sites, v.Ready E b

variable (hd : 5 ≤ d) (hg : Sizes d G)

def noParent {α : RightAction G (Fin 1)} (a : Labels ρ α) : Fragment ρ d D 1 α a :=
    { sites := []
      closed := by intro v h; contradiction
      price := by intro v h; contradiction
      weight_le := Nat.zero_le _
      ready := by
        intro E b h h'
        have he : a.total = a.cell 0 := by
          ext x
          rw [a.mem_total]
          exact ⟨fun ⟨i,hi⟩ => (Subsingleton.elim i (0 : Fin 1)) ▸ hi,fun hx => ⟨_,hx⟩⟩
        rw [he] at h'
        exact False.elim (h'.not_ge (h _)) }

def addLayer {m : ℕ} {β : RightAction G (Fin m)} (a : Labels ρ α) (p : Layer α β)
    (hp : ∀ i, (p.children i).action.Primitive) (hh : m ≤ D)
    (f : Fragment ρ d D m β (a.above p)) : Fragment ρ d D n α a :=
    { sites := a.parents p ++ f.sites
      closed := (a.parents_closed p).append f.closed
      price := by
        intro v hv
        exact (List.mem_append.mp hv).elim
          (a.parents_priced p hd hg hh hp v) (f.price v)
      weight_le := by
        rw [weight_append,labels_weight]
        have h := layer_halves p hp
        have h' := f.weight_le
        omega
      ready := by
        intro E b h h'
        by_cases hu : ∀ i, (E ∩ (a.above p).cell i).card ≤ b
        · obtain ⟨v,hv,hready⟩ := f.ready E b hu (by rwa [a.above_total])
          exact ⟨v,List.mem_append_right _ hv,hready⟩
        · obtain ⟨i,hi⟩ := not_forall.mp hu
          refine ⟨a.parent p i,List.mem_append_left _ (a.parent_mem _ _),?_,?_⟩
          · exact (lt_of_not_ge hi).le
          · exact fun j => h ((p.children i).atRow j) }


def flatten : {n : ℕ} → {α : RightAction G (Fin n)} → (a : Labels ρ α) →
    Hierarchy α → n ≤ D → Fragment ρ d D n α a
  | _,_,a,.single _,_ => noParent a
  | _,_,a,.layer p hp _ upper,hn =>
    let hh := p.parent_count.trans hn
    addLayer hd hg a p hp hh (flatten (a.above p) upper hh)

end GI.Selection
