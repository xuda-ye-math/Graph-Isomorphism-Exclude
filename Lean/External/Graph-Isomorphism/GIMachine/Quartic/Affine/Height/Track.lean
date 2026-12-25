module

public import GIMachine.Quartic.Affine.Height.Paid
public import GIMachine.Quartic.Affine.Height.Lists
public import GIMachine.Quartic.Affine.Height.Fold

@[expose] public section

/-!
# Appending the next column of a height computation

The current residual is represented by its own generators. Its lower
endpoint is the kernel node in the original domain, viewed inside
that residual. One delayed test per simple projection selects the
kernels to intersect. This appends one field to the existing table.
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.Height

open Formula Image GI.Faithful GI.Height.Compute GI.Vector.Affine.Search
open GI.RAM.Quartic.Aligned.Common
open GI.RAM.Quartic.Aligned.Common.Schedule.Iteration

theorem appendColumn (x : Task) (j : ℕ) (r : x.Stage j) :
    x.columns (r.advance pricer x.v.D x.onto x.K rfl) =
      x.columns r ++ Driver.frame ((Codec.permutation x.v.n).list.put
        ((r.update pricer x.v.D x.onto x.K rfl).gens.map x.v.act)) := by
  let u := r.update pricer x.v.D x.onto x.K rfl
  let f := fun i : Fin (j+1+1) =>
    (Codec.permutation x.v.n).list.put
      (((r.advance pricer x.v.D x.onto x.K rfl).entry i.val).gens.map x.v.act)
  have prev : (fun i : Fin (j+1) => f i.castSucc) = fun i =>
      (Codec.permutation x.v.n).list.put ((r.entry i.val).gens.map x.v.act) := by
    funext i
    simp only [f, Track.advance, Fin.val_castSucc, ite_eq_right (ne_of_lt i.isLt)]
  have last : f (Fin.last (j+1)) = (Codec.permutation x.v.n).list.put (u.gens.map x.v.act) := by
    simp only [f, Track.advance, Fin.val_last, ite_true, u]
  change GI.RAM.Quartic.Aligned.Common.fields (List.ofFn f) = _
  rw [List.ofFn_succ', List.concat_eq_append, prev, last,
    GI.RAM.Quartic.Aligned.Common.fields, List.flatMap_append, List.flatMap_singleton]
  rfl

variable {α : Type} {Γ : Context α}
    (x : α → Task) (j : α → ℕ) (r : ∀ a, (x a).Stage (j a))
    (hn : Num Γ (fun a => (x a).v.n)) (hj : Num Γ j)
    (hr : Word Γ (fun a => (x a).columns (r a)))
    (hk : Shown Γ (fun i => (x i).v) (fun i => (x i).k))

include hn hj hr hk in
theorem nextList (o : Operations) :
    Shown Γ (fun i => (x i).v)
      (fun i => ((r i).update pricer (x i).v.D (x i).onto (x i).K rfl).gens) := by
  let v := fun i => (x i).v
  let U := fun i => (r i).F
  let V := fun i => (v i).restrict (U i)
  let s := fun i => (r i).roots
  let K := fun i => (x i).K
  let B := fun i => (r i).low (K i) rfl
  let l := fun i => simpleMaps (V i).D (s i) (r i).roots_eq (B i)
  let n := fun i => (l i).length
  have ht : Shown Γ v (fun i => ((r i).entry (j i)).gens) := atColumn x j r hr j hj (fun _ => le_rfl)
  have hs : Shown Γ V s := expand U (fun i => ((r i).entry (j i)).generated) ht
  have hK : Shown Γ v (fun i => (K i).gens) :=
    Atom.Pointwise.reduced v (fun i => (x i).k) hn hk
  have hb : Shown Γ V (fun i => (B i).gens) :=
    lower (fun i => (K i).group) U (fun i => (K i).generated)
      (fun i => (r i).above (K i) rfl) hK
  have maps : Visible Γ V s l := o.enumerate V s (fun i => (r i).roots_eq) B hn hs hb
  have pass := paid (fun z : Σ i, Fin (n i) => x z.1) (fun z => j z.1) (fun z => r z.1)
    (hn.liftFin n) (hj.liftFin n) (hr.liftFin n) o.rate o.check
    (fun z => (l z.1).get z.2) (hs.liftFin n) maps.items
  let p := fun i (y : MapAt (V i)) =>
    Projection.paid (F := U i) y (y.rate pricer (s i) (r i).roots_eq) (V i).D (s i) (r i).lists (j i)
  have hw := maps.intersection (fun i => (r i).roots_eq) hn hs p pass
    (fun i => GI.Height.Compute.base (V i).D (s i) (B i) (some false)) (initialList (v := V) hn hs B hb)
  exact flatten v U (fun i => (r i).next pricer (v i).D (K i) rfl) hw

theorem advances (o : Operations) : Advances := by
  intro α Γ x j r hn hk hj hr
  have h := nextList x j r hn hj hr hk o
  exact (hr.append (Fields.frame_word h)).congr fun i => (appendColumn (x i) (j i) (r i)).symm

end GI.RAM.First.Quartic.Inflation.Affine.Height
