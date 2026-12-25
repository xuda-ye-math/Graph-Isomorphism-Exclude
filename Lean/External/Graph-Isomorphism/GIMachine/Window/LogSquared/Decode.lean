module

public import GIMachine.Window.LogSquared.Columns

@[expose] public section

/-!
# Recovering permutation tables from external values

Each permutation occupies three header cells and two cells per point.
The counted group has one additional row, the identity, even for a
trivial group. Only its tail contributes to the requested list.
-/

namespace GI.Faithful.Window.HJ
open RAM Formula RAM.First Cited Lang

variable {α : Type} {Γ : Context α} {n : α → ℕ} {g : ∀ a, Perm (n a)}
    {gs : ∀ a, List (Perm (n a))}

theorem width_num (hn : Num Γ n) (g : ∀ a, Perm (n a)) :
    Num Γ (fun a => (encPerm (g a)).cells.length) :=
  ((Num.const Γ 3).add ((Num.const Γ 2).mul hn)).congr (fun _ => (perm_length _).symm)

theorem decodePerm (hn : Num Γ n) (h : Word Γ (fun a => fields (encPerm (g a)).cells)) :
    Scan.Table Γ g := by
  have body : Stream Γ (fun a => (List.ofFn fun i => (g a i).val).map Val.nat) := by
    simpa only [encPerm,List.ofFn_eq_map,List.map_map,Function.comp_def] using
      (unlist (s := fun a => (List.finRange (n a)).map fun i => Val.nat (g a i)) h).2
  apply Scan.table hn
  let l := fun a => List.ofFn fun i => (g a i).val
  let j : ∀ z : Σ a, Fin (n a), Fin (l z.1).length :=
    fun z => ⟨z.2.val, by simp [l]⟩
  have stream : Stream (Γ.bindFin n) (fun z => (l z.1).map Val.nat) := Word.liftFin body n
  have row := Stream.get (l := fun z : Σ a, Fin (n a) => l z.1) (f := fun _ => Val.nat) stream
    (Num.const _ 2) (fun _ _ => rfl) (i := j) (Num.finIndex Γ n)
  apply (row.field (Num.const _ 1)).congr
  intro z
  rw [cells_nat,field_fields _ _ (by simp)]
  change (l z.1).get (j z) = _
  simp [l,j]

theorem decodeGroup (hn : Num Γ n)
    (h : Word Γ (fun a => fields (encGroup (gs a)).cells)) : Image.PermList Γ gs := by
  have group : Stream Γ (fun a => [.nat (n a),.list ((1 :: gs a).map encPerm)]) :=
    (unlist h).2
  have rest := (group.split (Num.const _ 2)).2
  have rows : Word Γ (fun a => fields (Val.list ((1 :: gs a).map encPerm)).cells) := by
    apply Word.congr rest
    intro a
    rw [cellsList_cons,cellsList_nil,List.append_nil]
  obtain ⟨count,data⟩ := unlist rows
  have len : Num Γ (fun a => (gs a).length) :=
    (count.sub (Num.const _ 1)).congr (fun _ => by simp)
  have items : Stream Γ (fun a => (gs a).map encPerm) :=
    (Stream.split (v := fun a => encPerm (1 : Perm (n a))) data
      (width_num hn (fun _ => 1))).2
  let k := fun a => (gs a).length
  have seq : Stream (Γ.bindFin k) (fun z => (gs z.1).map encPerm) :=
    Word.liftFin items k
  have row := Stream.get (l := fun z => gs z.1) (f := fun _ => encPerm) seq
    ((Num.const _ 3).add ((Num.const _ 2).mul (hn.liftFin k)))
    (fun _ => perm_length) (i := Sigma.snd) (Num.finIndex Γ k)
  exact Image.PermList.build len
    (Restrict.flatMap_word (l := gs) (f := fun a => (Codec.permutation (n a)).put)
      len (decodePerm (hn.liftFin k) row))

end GI.Faithful.Window.HJ
