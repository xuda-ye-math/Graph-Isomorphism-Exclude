module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Select.Recode

@[expose] public section

/-!
# An ordered kernel computation with arbitrary bases

The auxiliary action need not be faithful. The two lists of points
are the exact lists used by the semantic kernel algorithm. Neither
of them is required to be the order defining the permutation tables.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

open Formula Image GI.Faithful GI.Position GI.Position.Batches GI.Position.Equalizer
open GI.RAM.ShortRead GI.RAM.First.Affine.Chart
open EqualizerRAM

open Atom

def view {H P : Type} [Group H] [DecidableEq H] [Fintype P] [DecidableEq P]
    (ρ : RightAction H P) (hρ : Function.Injective ρ.toPerm) {n : ℕ} (v : P ≃ Fin n) :
    Atom.View where
  G := H
  X := P
  D :=
    { ρ := ρ
      faithful := hρ
      points := (List.finRange n).map v.symm
      covers := fun x => List.mem_map.mpr ⟨v x,List.mem_finRange _,v.symm_apply_apply _⟩
      nodup := (List.nodup_finRange _).map v.symm.injective }
  n := n
  e := v
  order := by simp [List.map_map, Function.comp_def]

variable {α : Type} {Γ : Formula.Context α} {n m : α → ℕ}

theorem shift_numbers {xs : α → List ℕ} (hn : Num Γ n)
    (hx : Word Γ (fun i => Codec.nat.list.put (xs i))) :
    Word Γ (fun i => Codec.nat.list.put ((xs i).map (n i + ·))) := by
  let k := fun i => (xs i).length
  have hk := Restrict.count_num hx
  have val := Restrict.get_num (xs := fun z : Σ i, Fin (k i) => xs z.1)
    (hx.liftFin k) (i := Sigma.snd) (Num.finIndex Γ k)
  have data := Restrict.map_fields_word (l := xs) (f := fun i y => n i + y)
    hk ((hn.liftFin k).add val)
  apply (hk.put.append data).congr
  intro i
  change _ = Codec.nat.put ((xs i).map _).length ++ _
  rw [List.length_map]
  rfl

theorem kernel_aux (v : α → View) (s : ∀ i, List (v i).G)
    {Y : α → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    (σ : ∀ i, RightAction (v i).G (Y i))
    (e : ∀ i, Y i ≃ Fin (m i)) (ps : ∀ i, List (v i).X) (ys : ∀ i, List (Y i))
    (hn : Num Γ (fun i => (v i).n)) (hm : Num Γ m)
    (hp : Word Γ (fun i => Codec.nat.list.put ((ps i).map fun x => ((v i).e x).val)))
    (hy : Word Γ (fun i => Codec.nat.list.put ((ys i).map fun y => (e i y).val)))
    (hs : PermList Γ (fun i => (s i).map (v i).act))
    (ht : PermList Γ (fun i => (s i).map
      ((e i).permCongrHom.toMonoidHom.comp (σ i).toPerm))) :
    PermList Γ (fun i => ((v i).D.ρ.kernelList (σ i) (ps i) (ys i) (s i)).map
      (v i).act) := by
  let w := fun i => Pointwise.joined (v i) (σ i) (e i)
  let u := fun i => ⇑(v i).act
  let z := fun i => ⇑(w i).act
  let t := fun i => ⇑((e i).permCongrHom.toMonoidHom.comp (σ i).toPerm)
  have hz := Pointwise.join_list (m := m) s u z t hn hm hs ht
    (fun i => Pointwise.left_action (v i) (σ i) (e i))
    (fun i => Pointwise.right_action (v i) (σ i) (e i))
  have h := Pointwise.fastPointwise w s (fun i => (ys i).map Sum.inr)
    (fun i => (ps i).map Sum.inl) (hn.add hm) hz
    ((shift_numbers hn hy).congr fun i => by
      simp only [List.map_map]
      exact congrArg Codec.nat.list.put (List.map_congr_left fun y _ =>
        (congrArg Fin.val (Pointwise.number_right (v i) (σ i) (e i) y)).symm))
    (hp.congr fun i => by
      rw [List.map_map]
      exact congrArg Codec.nat.list.put (List.map_congr_left fun x _ =>
        (congrArg Fin.val (Pointwise.number_left (v i) (σ i) (e i) x)).symm))
  exact Pointwise.left_list (m := m)
    (fun i => (v i).D.ρ.kernelList (σ i) (ps i) (ys i) (s i))
    u z hn hm h (fun i => Pointwise.left_action (v i) (σ i) (e i))

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

