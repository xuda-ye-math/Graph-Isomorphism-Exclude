module

public import Isomorphism.First.Quartic.Ordinary.Regular.Packets
public import GIMachine.Window.Table

@[expose] public section

/-!
# Elementary and row replies

The affine reply is numbered in the leaf action or in its top
action. The one-point reduction bounds both degrees. A restored row
reply is a compact pair on the original degree. No bound on the
length of the question itself is needed.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.ActiveCharges

open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame GI.Tasks


open GI.RAM GI.Quartic.Large.Linear

open scoped IsMulCommutative GI.Faithful.Layer.Slice

set_option exponentiation.threshold 1024

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d} {F : Frame j}

private theorem raiseDegree {s n m : ℕ} (hm : 16 ≤ m) (hs : 1 ≤ s) (hn : n ≤ m^s) :
    n + 2 ≤ m^(s+1) := by
  have h : m ≤ m^s := Nat.le_self_pow (by omega) _
  rw [pow_succ]
  exact le_trans (b := m^s*2) (by omega) (Nat.mul_le_mul_left _ (by omega))

private theorem response {G : Type} [Group G] {n : ℕ} (ρ : G →* Perm n)
    (a : Option (GeneratorCoset G)) (ha : Tables.Compact n a)
    (hn : n ≤ (j.single hd).measure^6) : (Jobs.response ρ a).length ≤ j.measure^395 := by
  have hm : n ≤ j.measure^78 :=
    hn.trans ((Nat.pow_le_pow_left (j.single_size hd) 6).trans_eq (pow_mul _ 13 6).symm)
  have h := Nat.pow_le_pow_left (raiseDegree j.min_measure (by decide) hm) 5
  rw [← Nat.pow_mul] at h
  apply le_trans (Jobs.response_length ρ a ha)
  apply le_trans _ ((GI.Faithful.Payload.polynomial n).trans h)
  omega

theorem affine (m : ℕ) (q : Elementary.Call F hd k) (a : q.Reply) (ha : q.Good a) :
    ((Jobs.affinePacket m q).reply a).length ≤ j.measure^395 := by
  obtain ⟨B,U,_,z,hl,b⟩ := q
  cases b with
  | top t =>
    refine response (j := j) (hd := hd) (z.top F).range.subtype a ?_ ?_
    · intro y hy
      have h := (show t.job.Good a from ha).2 y hy
      rw [Nat.card_eq_fintype_card,Fintype.card_fin] at h
      rw [pow_two]
      exact h
    · have h := (j.single hd).degree_le
      change j.degree + 1 + 2 ≤ (j.single hd).measure at h
      exact F.degree_le.trans ((by omega : j.degree ≤ (j.single hd).measure).trans
        (Nat.le_self_pow (by decide) _))
  | active _ _ =>
    refine response (j := j) (hd := hd) (Jobs.cover z.leaf.frame) a ?_ z.leaf.size.degree
    intro y hy
    simpa only [Nat.card_eq_fintype_card,pow_two] using
      (show z.leaf.job.Good a from ha).2 y hy

private theorem pair_length (x : Perm j.degree × Perm j.degree) :
    (((Codec.permutation _).pair (Codec.permutation _)).put x).length ≤ 2*j.measure^2 := by
  have h₁ := (Window.table_length x.1).trans (Nat.pow_le_pow_left j.header.1 2)
  have h₂ := (Window.table_length x.2).trans (Nat.pow_le_pow_left j.header.1 2)
  change ((Codec.permutation _).put x.1 ++ (Codec.permutation _).put x.2).length ≤ _
  rw [List.length_append]
  omega

theorem rows {b : Bool} (s : F.Stage b)
    (w : GeneratorCoset (j.cover.group × j.cover.group))
    (a : (Stage.Job.rows (s := s) w).Reply)
    (ha : Tables.Compact (j.degree+j.degree) a) :
    (Rows.reply s w a).length ≤ j.measure^5 := by
  have hm := j.min_measure
  cases a with
  | none => exact Nat.one_le_pow _ _ (by omega)
  | some z =>
    let p := (Codec.permutation j.degree).pair (Codec.permutation j.degree)
    let w' := Rows.value (fun g : s.G w => g.val.val) z
    have hz : w'.1.length ≤ 4*j.measure^2 := by
      rw [show w'.1.length = z.generators.length from List.length_map _]
      apply (ha z rfl).trans
      have ht := Nat.pow_le_pow_left (Nat.add_le_add j.degree_le_measure j.degree_le_measure) 2
      rw [show (j.measure + j.measure)^2 = 4*j.measure^2 by ring] at ht
      exact ht
    have h := p.list_length_le w'.1 (2*j.measure^2) (fun x _ => pair_length (j := j) x)
    have ht := Nat.mul_le_mul_right (2*j.measure^2) hz
    rw [show 4*j.measure^2 * (2*j.measure^2) = 8*j.measure^4 by ring] at ht
    have hp : (p.put w'.2).length ≤ 2*j.measure^2 := pair_length (j := j) _
    have h₂ := Nat.pow_le_pow_right (show 1 ≤ j.measure by omega) (by decide : 2 ≤ 4)
    have h₁ := Nat.one_le_pow 4 j.measure (by omega)
    change (true :: (p.list.put w'.1 ++ p.put w'.2)).length ≤ _
    rw [List.length_cons,List.length_append,show j.measure^5 = j.measure^4*j.measure by ring]
    apply le_trans _ (Nat.mul_le_mul_left (j.measure^4) hm)
    omega

end GI.Quartic.OrdinaryRAM.Regular.ActiveCharges
