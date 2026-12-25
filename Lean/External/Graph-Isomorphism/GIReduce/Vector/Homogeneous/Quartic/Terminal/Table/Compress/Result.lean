module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Compress.Dialogue

@[expose] public section

/-!
# Table-size bounds for the compressed dialogue

The local work allows both reading the old packet and writing the
compressed one. The former can depend on the class parameter. The
new request length is polynomial in the original table measure alone.
The number of calls is unchanged on the induced trace.
-/

namespace GI.Vector.Homogeneous.Terminal.Compress

open GI.Faithful GI.Tables

variable {G L α : Type} [Group G] [Group L] {k s d n W : ℕ} {μ : G →* L} {r : Rates}

variable (R : Numbered k s G) (t : Tables.Input G) (q : Dialogue d r n G k α)

def fee (op : ℕ) := 16 + 2 * op

theorem charge_le (w : Call d r n G k) (hw : t.measure R ≤ W) (h : w.val.measure R ≤ W) :
    charge R t w ≤ W ^ (14 + 2 * r.operation) := by
  have hn : 2 ≤ W := le_trans (by decide : 2 ≤ 16) ((t.min_measure R).trans hw)
  have u : w.val.measure R + t.measure R ^ bits ≤ W ^ 14 :=
    Size.plus hn (Size.one h) (Nat.pow_le_pow_left hw bits)
  have v : w.val.measure R + t.measure R ≤ W ^ 2 := Size.add hn (Size.one h) (Size.one hw)
  apply Size.mul u
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left v _

theorem size (h : Singles q) (f : ∀ w : Call d r n G k, w.val.Reply) :
    ∀ z ∈ (apply R t q).requests f, z.val.measure R ≤ t.measure R ^ bits := by
  rw [requests]
  intro z hz
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
  obtain ⟨hk,a,b,e⟩ := h _ w hw
  change (question R w.val).measure R ≤ _
  rw [e]
  exact pair_size R hk a b t

theorem within (h : Singles q) (hw : t.measure R ≤ W)
    (hp : ∀ f, Query.Within (fun z => z.val.measure R) f q ⟨W,W,W⟩) :
    ∀ f, Query.Within (fun z => z.val.measure R) f (apply R t q)
      ⟨W ^ fee r.operation,W,t.measure R ^ bits⟩ := by
  intro f
  let g := Query.induced (issue R t) f
  have hq := hp g
  refine ⟨?_,?_,size R t q h f⟩
  · have hn : 2 ≤ W := le_trans (by decide : 2 ≤ 16) ((t.min_measure R).trans hw)
    let p := 14 + 2 * r.operation
    have bound := hq.totalCost (charge R t) (W ^ p) (fun w e => charge_le R t w hw e)
    have he : fee r.operation = 1 + p + 1 := by unfold fee p; omega
    change (apply R t q).localCost f ≤ W ^ fee r.operation
    rw [localCost,he]
    refine bound.trans ?_
    exact Size.add hn (Size.up hn (Size.one (le_refl W)) (Nat.le_add_right _ p))
      (Size.mul (Size.one (le_refl W)) (le_refl (W ^ p)))
  · rw [requests,List.length_map]
    exact hq.2.1

end GI.Vector.Homogeneous.Terminal.Compress
