module

public import GIMachine.First.Atom.Probe.Centralize
public import GIMachine.First.Atom.Probe.Regular.Elements

@[expose] public section

/-!
# Bounded enumeration in a centralizer coset

Use the pair centralizer bound for the subgroup encoded by a successful
answer. When the centralizer search fails, the empty generator list
still generates a subgroup of the same centralizer. This gives a common
bound before the final test for success.
-/

noncomputable section

namespace GI.RAM.First.Atom.Probe

open Formula Image

theorem subgroup_le (v : View) (z : Answer v) (C : Subgroup v.G)
    (hc : Service.accepts z ⊆ (C : Set v.G)) :
    listGroup (z.getD ([],1)).1 ≤ C := by
  cases z with
  | none => simp [listGroup]
  | some p =>
    obtain ⟨s,u⟩ := p
    have hu : u ∈ C := hc (mem_rightSet_self _ _)
    intro x hx
    have h := C.mul_mem (hc ((mul_mem_rightSet _ _ _).mpr hx)) (C.inv_mem hu)
    rwa [mul_inv_cancel_right] at h

theorem subgroup_size (v : View) (s : List v.G) (x y : v.X) (r : v.G)
    (htop : listGroup s = ⊤) (hp : v.D.ρ.Primitive) :
    Nat.card (listGroup ((v.D.centralize (v.D.pairList s x y) r).getD ([],1)).1) ≤
      Fintype.card v.X ^ 3 := by
  have : Finite v.G := Finite.of_injective _ v.faithful
  let C := Subgroup.centralizer (Service.pair v.D.ρ x y : Set v.G)
  have size : Nat.card C ≤ Fintype.card v.X ^ 3 := by
    rw [← Nat.card_eq_fintype_card]
    exact Service.pair_bound hp v.D.faithful x y
  refine (Subgroup.card_le_of_le (subgroup_le v _ C ?_)).trans size
  intro g hg
  rw [v.D.centralize_iff,v.D.pairList_eq s x y htop] at hg
  exact hg.2

variable {α : Type} {Γ : Context α} (v : α → View)

theorem unpack (z : ∀ a, Answer (v a)) (c : α → ℕ)
    (hn : Num Γ (fun a => (v a).n)) (hz : Saved Γ v z) (hc : Num Γ c)
    (hsize : ∀ a, Nat.card (listGroup ((z a).getD ([],1)).1) ≤ c a) :
    PermList Γ (fun a => (Service.Domain.unpack (z a) (c a)).map (v a).act) := by
  let s := fun a => ((z a).getD ([],1)).1
  let u := fun a => ((z a).getD ([],1)).2
  have he := Regular.elements v s c hn (tail v z hn hz) hc hsize
  have h := translate v (fun a => Service.elements (s a) (c a)) u hn he (current v z hn hz)
  apply (Word.iteEq (output v z hn hz).count (Num.const Γ 0)
    (PermList.empty (fun a => (v a).n)) h).congr
  intro a
  dsimp only [s,u]
  cases z a with
  | none => rfl
  | some p => cases p; rfl

end GI.RAM.First.Atom.Probe
