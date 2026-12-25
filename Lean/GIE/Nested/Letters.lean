module

public import GIE.Records.Binary
public import GIE.Records.Recode

@[expose] public section

/-! # A record has one moving marker set and a set of names -/

noncomputable section
namespace GIE.Nested

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Columns GIE.Transport GIE.Wire Equiv
open GIE.Records GIE.Records.Weighted

variable {u c : ℕ}

abbrev Raw (c u : ℕ) := Name c × List (Name u)
abbrev Key (c u : ℕ) := Name c × Family (Fin u)
abbrev Data (c u : ℕ) := List (Weighted (Raw c u))

def key (x : Raw c u) : Key c u := (x.1,x.2.toFinset)

def content (X : Data c u) := X.map (Weighted.map key)

def rawWord (x : Raw c u) := pair (roster x.1) (Columns.code x.2)

def union (X : Data c u) : Support u :=
  let l := (X.filter (fun a => decide (a.weight ≠ 0))).flatMap (fun a => a.key.2)
  ⟨l.dedup,List.nodup_dedup _⟩

def send (g : Perm (Fin u)) : Perm (Name u) where
  toFun := push g⁻¹
  invFun := push g
  left_inv := push_cancel g
  right_inv := push_inv g

def act (g : Perm (Fin u)) : Perm (Family (Fin u)) where
  toFun A := move A g
  invFun A := move A g⁻¹
  left_inv A := by dsimp only; rw [← move_mul,mul_inv_cancel,move_one]
  right_inv A := by dsimp only; rw [← move_mul,inv_mul_cancel,move_one]

def change (r : Perm (Fin c)) (g : Perm (Fin u)) : Perm (Key c u) :=
  (send r).prodCongr (act g)

theorem moves (A : Family (Fin u)) (g : Perm (Fin u)) (s : Name u) :
    send g s ∈ move A g ↔ s ∈ A :=
  Finset.mem_map' _

theorem occurs {X : Data c u} {s : Name u} :
    s ∈ (union X).family ↔ ∃ t x, mass (content X) t x ≠ 0 ∧ s ∈ x.2 := by
  simp only [union,Support.family,List.mem_toFinset,List.mem_dedup,List.mem_flatMap,
    List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨a,⟨ha,hp⟩,hs⟩
    refine ⟨a.tag,key a.key,?_,List.mem_toFinset.mpr hs⟩
    have h : a.weight ∈ (content X).map (contribution a.tag (key a.key)) :=
      List.mem_map.mpr ⟨Weighted.map key a,List.mem_map_of_mem ha,by simp [contribution,Weighted.map]⟩
    exact Nat.ne_of_gt ((Nat.pos_of_ne_zero hp).trans_le (List.single_le_sum
      (fun _ _ => Nat.zero_le _) _ h))
  · rintro ⟨t,x,h,hs⟩
    obtain ⟨b,hb,_,rfl,w⟩ := witness h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    exact ⟨a,⟨ha,w⟩,List.mem_toFinset.mp hs⟩

theorem supported (X : Data c u) :
    Supported (content X) (fun x => x.2 ⊆ (union X).family) := by
  intro a ha hw s hs
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  simp only [union,Support.family,List.mem_toFinset,List.mem_dedup,List.mem_flatMap,
    List.mem_filter,decide_eq_true_eq]
  exact ⟨b,⟨hb,hw⟩,List.mem_toFinset.mp hs⟩

theorem necessary {X Y : Data c u} {r : Perm (Fin c)} {g : Perm (Fin u)}
    (h : carries (content X) (content Y) (change r g)) :
    move (union X).family g = (union Y).family := by
  rw [move_iff]
  intro s
  rw [occurs,occurs]
  constructor
  · rintro ⟨t,x,hx,hs⟩
    exact ⟨t,change r g x,by rwa [← h],(moves x.2 g s).mpr hs⟩
  · rintro ⟨t,y,hy,hs⟩
    obtain ⟨x,rfl⟩ := (change r g).surjective y
    exact ⟨t,x,by rwa [h],(moves x.2 g s).mp hs⟩

end GIE.Nested
