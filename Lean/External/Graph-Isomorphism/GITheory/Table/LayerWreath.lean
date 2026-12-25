module

public import GITheory.Table.Layer
public import GITheory.Table.SharedBase

@[expose] public section

/-!
# Aligning a pair of blocks by one transporter

For a transporter u out of a source block, enumerate the target children
in the u-images of the source order. Copy the stabilizer element into
every coordinate and multiply the common base by u. The resulting local
maps equal the transported group element, and the outer permutation selects
exactly the column containing the image of each child.
-/

namespace GI.Tables.Layer

variable {G : Type} [Group G] {n m : ℕ}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (p : Layer ρ σ) (a : Fin m)

abbrev Local := Wreath G (p.children a).Index

def copy : σ.stabilizer a →* p.Local a where
  toFun z := ⟨fun _ => z.val, (p.children a).action.toPerm z⟩
  map_one' := Wreath.ext rfl (map_one _)
  map_mul' _ _ := Wreath.ext rfl (map_mul _ _ _)

def translate (u : G) : p.Local a := ⟨fun _ => u, 1⟩

def aligned (T : Table G (Fin n)) (u : G) : Table G (p.children a).Index :=
  fun i j => T ((p.children a).atRow i) (ρ.act ((p.children a).atRow j) u)

theorem rectangle {T : Table G (Fin n)} (h : Rectangle T) (u : G) :
    Rectangle (p.aligned a T u) := fun _ _ _ _ _ _ _ hx hy hz => h hx hy hz

def localSet (T : Table G (Fin n)) (u : G) : Set (p.Local a) :=
  {w | ∀ i, w.base i ∈ p.aligned a T u i (w.outer⁻¹ i)}

def track (u : G) : Set (p.Local a) :=
  {w | ∃ z : σ.stabilizer a, p.copy a z * p.translate a u = w}

theorem track_shared (u : G) : p.track a u ⊆ shared G (p.children a).Index := by
  rintro _ ⟨z, rfl⟩
  exact fun _ _ => rfl

theorem track_iff (u : G) (w : p.Local a) :
    w ∈ RightSet (p.copy a).range (p.translate a u) ↔ w ∈ p.track a u := by
  rw [mem_rightSet]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, by rw [hz, inv_mul_cancel_right]⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z, (mul_inv_cancel_right _ _).symm⟩

theorem aligned_iff (T : Table G (Fin n)) (u : G) (z : σ.stabilizer a) :
    p.copy a z * p.translate a u ∈ p.localSet a T u ↔
      z.val * u ∈ p.table T a (σ.act a u) := by
  have hz : σ.act a z.val = a := z.property
  rw [p.table_iff, σ.act_mul, hz, and_iff_right rfl]
  have he (i : (p.children a).Index) :
      ρ.act ((p.children a).atRow ((p.copy a z * p.translate a u).outer⁻¹ i)) u =
        ρ.act ((p.children a).atRow i) (z.val * u) := by
    have ho : (p.copy a z * p.translate a u).outer = (p.children a).action.toPerm z :=
      mul_one _
    rw [ho, RightAction.inv_toPerm_apply, (p.children a).equivariant,
      RightAction.comap_act, ρ.act_mul]
    rfl
  constructor
  · intro h x hx
    obtain ⟨i, rfl⟩ := p.child_index a hx
    rw [← he]
    exact h i
  · intro h i
    rw [aligned, he]
    exact h _ (p.parent_at a i)

theorem block_image (T : Table G (Fin n)) (u : G) (i : (p.children a).Index) :
    Shared.read i '' (p.localSet a T u ∩ p.track a u) = p.table T a (σ.act a u) := by
  ext g
  constructor
  · rintro ⟨w, ⟨hw, z, rfl⟩, rfl⟩
    exact (p.aligned_iff a T u z).mp hw
  · intro h
    have hm := ((p.table_iff _ _ _ _).mp h).1
    let z : σ.stabilizer a := ⟨g * u⁻¹, by
      rw [RightAction.mem_stabilizer, σ.act_mul, hm, σ.act_inv]⟩
    have he : z.val * u = g := inv_mul_cancel_right _ _
    exact ⟨_, ⟨(p.aligned_iff a T u z).mpr (he.symm ▸ h), ⟨z, rfl⟩⟩, he⟩

end GI.Tables.Layer
