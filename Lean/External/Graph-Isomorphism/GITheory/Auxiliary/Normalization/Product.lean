module

public import GITheory.Auxiliary.Normalization.Frame
public import GITheory.Group.Simple.Diagonal
public import GITheory.Group.Simple.Subnormal

@[expose] public section

/-!
# Identifying the final direct product

Different surviving cells have different kernels. This is exactly the
condition needed for a subdirect product of the simple images to be
the full product. Independent copies use disjoint index types.
-/

namespace GI.Auxiliary.Normalization

open Equiv

variable {G X : Type*} [Group G] [DecidableEq X]
  {π : G →* Perm X} {s : ℕ} {K L : Subgroup G}

namespace Frame

variable (f : Frame π s)

def Ready (c : Cell X) (hc : c ∈ f.cells) : Prop :=
  threshold s ≤ c.size ∧ c.pending = false ∧
    alternatingGroup c.points ≤ (c.perm (f.valid c hc).stable).range

def Separate : Prop :=
  ∀ c ∈ f.cells, ∀ d ∈ f.cells, (∀ g ∈ f.K, c.Fixed π g ↔ d.Fixed π g) → c = d

structure Normal : Prop where
  ready : ∀ c, ∀ hc : c ∈ f.cells, f.Ready c hc
  separate : f.Separate

abbrev Labels := ↥f.cells.toFinset

abbrev Factor (i : f.Labels) := ↥(alternatingGroup i.val.points)

abbrev Product := ∀ i : f.Labels, f.Factor i

theorem listed (i : f.Labels) : i.val ∈ f.cells := List.mem_toFinset.mp i.property

theorem total_size : ∑ i : f.Labels, i.val.size ≤ s := by
  rw [Finset.sum_coe_sort]
  have h := f.width
  unfold volume at h
  have he : f.cells.dedup.toFinset = f.cells.toFinset := by ext; simp
  rw [← he,List.sum_toFinset _ (List.nodup_dedup _)]
  exact (List.Sublist.sum_le_sum ((List.dedup_sublist f.cells).map Cell.size) (fun _ _ => Nat.zero_le _)).trans h

variable {f} (h : f.Normal)

namespace Normal

include h in
theorem sizes (i : f.Labels) : threshold s ≤ Nat.card i.val.points ∧
    Nat.card i.val.points ≤ Normalization.width s := by
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  exact ⟨(h.ready _ (f.listed i)).1,(f.valid _ (f.listed i)).cap⟩

include h in
theorem five (i : f.Labels) : 5 ≤ Nat.card i.val.points :=
  le_trans (by decide : 5 ≤ 8) ((eight s).trans (h.sizes i).1)

def projection (i : f.Labels) : f.K →* f.Factor i :=
  let v := f.valid i.val (f.listed i)
  (i.val.perm v.stable).codRestrict (alternatingGroup i.val.points)
    fun g => v.even (h.ready _ (f.listed i)).2.1 ⟨g,rfl⟩

theorem onto (i : f.Labels) : Function.Surjective (h.projection i) := by
  intro p
  obtain ⟨g,hg⟩ := (h.ready _ (f.listed i)).2.2 p.property
  exact ⟨g,Subtype.ext hg⟩

theorem ker (i : f.Labels) (g : f.K) :
    g ∈ (h.projection i).ker ↔ i.val.Fixed π g.val := by
  rw [MonoidHom.mem_ker,Subtype.ext_iff]
  exact i.val.perm_one (f.valid i.val (f.listed i)).stable g

theorem distinct : Function.Injective fun i => (h.projection i).ker := by
  intro i j he
  dsimp only at he
  apply Subtype.ext
  apply h.separate _ (f.listed i) _ (f.listed j)
  intro g hg
  rw [← h.ker i ⟨g,hg⟩,← h.ker j ⟨g,hg⟩,he]

def coordinates : f.K →* f.Product := MonoidHom.pi h.projection

theorem bijective : Function.Bijective h.coordinates := by
  constructor
  · apply (MonoidHom.ker_eq_bot_iff _).mp
    apply bot_unique
    intro g hg
    change g = 1
    apply Subtype.ext
    apply f.faithful g.val g.property
    intro c hc
    let i : f.Labels := ⟨c,List.mem_toFinset.mpr hc⟩
    exact (h.ker i g).mp (MonoidHom.mem_ker.mpr (congrFun (MonoidHom.mem_ker.mp hg) i))
  · intro p
    obtain ⟨g,hg⟩ := Simple.independent h.projection Set.univ (Set.finite_univ)
      (fun i _ => alternatingGroup.isSimpleGroup (h.five i))
      (fun i _ => Alternating.perfect (h.five i)) (fun i _ => h.onto i)
      h.distinct.injOn p
    exact ⟨g,funext fun i => hg i (Set.mem_univ _)⟩

end Normal
end Frame

end GI.Auxiliary.Normalization
