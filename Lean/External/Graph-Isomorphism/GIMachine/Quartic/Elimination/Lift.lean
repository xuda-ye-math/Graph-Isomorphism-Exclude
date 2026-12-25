module

public import GIMachine.Quartic.Elimination.Augment
public import GIMachine.Quartic.Elimination.Project

@[expose] public section

/-!
# Reading and constructing homogeneous coordinates

The leading scalar is counted in the vector width. The value fields of
the remaining coordinates are preserved when it is inserted or removed.
-/

namespace GI.RAM.Quartic.Elimination

open GI.FiniteAlgebra

open Formula

variable {α : Type} {Γ : Context α} {p : α → ℕ} [∀ a, Fact (p a).Prime]
    {V : α → Type} [∀ a, AddCommGroup (V a)] [∀ a, Module (ZMod (p a)) (V a)]
    {cs ds : ∀ a, List (V a →ₗ[ZMod (p a)] ZMod (p a))} {xs ys : ∀ a, List (V a)}

theorem zero_row (cs : ∀ a, List (V a →ₗ[ZMod (p a)] ZMod (p a)))
    (hc : Num Γ (fun a => (cs a).length)) :
    Word Γ (fun a => row (cs a) 0) := by
  apply write_row hc
  exact (Coeff.zero _ _).congr fun _ => (map_zero _).symm

theorem neg_row {x : ∀ a, V a} (hp : Num Γ p)
    (hx : Word Γ (fun a => row (cs a) (x a))) :
    Word Γ (fun a => row (cs a) (-x a)) := by
  apply write_row (width hx)
  exact ((all_values hx).neg (hp.liftFin _)).congr fun _ => (map_neg _ _).symm

theorem write_lift (z : ∀ a, ZMod (p a) × V a)
    (hk : Coeff Γ (fun a => (z a).1))
    (hx : Word Γ (fun a => row (cs a) (z a).2)) :
    Word Γ (fun a => row (lifted (cs a)) (z a)) := by
  have data : Word Γ (fun a => fields (values (cs a) (z a).2)) :=
    (hx.afterFields (Num.const _ 1)).congr fun _ => First.Restrict.after_one _ _
  exact (((width hx).add (Num.const _ 1)).put.append (hk.put.append data)).congr
    fun _ => (lifted_row ..).symm

theorem read_lift {z : ∀ a, ZMod (p a) × V a}
    (hc : Num Γ (fun a => (cs a).length))
    (h : Word Γ (fun a => row (lifted (cs a)) (z a))) :
    Coeff Γ (fun a => (z a).1) ∧ Word Γ (fun a => row (cs a) (z a).2) := by
  have w := h.congr fun _ => lifted_row ..
  obtain ⟨hk,hw⟩ := First.Labels.readNat (First.Labels.readNat w).2
  refine ⟨hk,(hc.put.append hw).congr ?_⟩
  intro a
  simp only [row,Codec.list,values,List.length_map,fields]

theorem augmented_word (hp : Num Γ p) (hc : Num Γ (fun a => (cs a).length))
    (hx : Word Γ (fun a => rows (cs a) (xs a))) :
    Word Γ (fun a => rows (lifted (cs a))
      ((1,0) :: (xs a).map (LinearMap.inr (ZMod (p a)) (ZMod (p a)) (V a)))) := by
  let n := fun a => (xs a).length
  let f := fun a => LinearMap.inr (ZMod (p a)) (ZMod (p a)) (V a)
  have origin := write_lift (V := V) (cs := cs) (fun _ => (1,0)) (Coeff.one hp) (zero_row cs hc)
  have entry := write_lift (Γ := Γ.bindFin n) (p := fun z => p z.1)
    (V := fun z => V z.1) (cs := fun z => cs z.1)
    (fun z => f z.1 ((xs z.1).get z.2)) (Coeff.zero _ _) (all_rows hc hx)
  have tailWord := map_rows (l := xs) (cs := fun a => lifted (cs a))
    (fun a => f a) (count hx) entry
  exact append_rows (singleton origin) tailWord

end GI.RAM.Quartic.Elimination
