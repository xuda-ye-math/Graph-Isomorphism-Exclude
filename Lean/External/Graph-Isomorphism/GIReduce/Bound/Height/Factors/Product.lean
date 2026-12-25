module

public import GIReduce.Bound.Height.Factors.Enumeration

@[expose] public section

/-!
# Product coordinates from the enumeration

Independent lifts in the derived subgroup exist before quotienting
the permutation cover. In a represented layer these coordinates
identify its entire derived subgroup. The number of positions is
bounded by the binary logarithm of the represented group order.
-/

namespace GI.Height.Compute.Enumeration

open Function Subgroup

variable {G H : Type} [Group G] [Group H] {π : G →* H} {n : ℕ}
    (e : Enumeration π n) (hπ : Surjective π)

abbrev Values := ∀ i : e.Index, e.target i

def joint : G →* e.Values := MonoidHom.pi e.p

theorem derived_lift (z : e.Values) :
    ∃ g ∈ commutator G, ∀ i, e.p i g = z i := by
  have hz : Simple.OnDiagonals e.p Set.univ z := by
    intro i _ j _ f hf
    have he : (e.p i).ker = (e.p j).ker := by
      ext x
      rw [MonoidHom.mem_ker,MonoidHom.mem_ker,← hf,map_eq_one_iff f f.injective]
    obtain rfl := e.injective he
    obtain ⟨x,hx⟩ := e.onto i (z i)
    rw [← hx,hf]
  have hm (i : e.Index) : (commutator G).map (e.p i) = ⊤ := by
    rw [map_commutator_eq,MonoidHom.range_eq_top.mpr (e.onto i),← commutator_def,
      Group.IsPerfect.commutator_eq_top]
  obtain ⟨x,hx,hu⟩ := Simple.lift_diagonal e.p _ Set.finite_univ
    (fun _ _ => inferInstance) (fun _ _ => inferInstance) (fun i _ => e.onto i)
    (commutator G) (fun i _ => hm i) z hz
  exact ⟨x,hx,fun i => hu i (Set.mem_univ _)⟩

noncomputable def system := MonoidHom.pi (e.coordinate hπ)

theorem system_apply (g : G) : e.system hπ (π g) = e.joint g :=
  funext fun i => e.coordinate_apply hπ i g

theorem system_onto : Surjective ((e.system hπ).comp (commutator H).subtype) := by
  intro z
  obtain ⟨x,hx,he⟩ := e.derived_lift z
  exact ⟨⟨π x,Subgroup.map_derivedSeries_le_derivedSeries π 1 ⟨x,hx,rfl⟩⟩,
    (e.system_apply hπ x).trans (funext he)⟩

theorem system_kernel (h : Layer H) : (e.system hπ).ker = center H := by
  ext x
  rw [MonoidHom.mem_ker,h.center_iff]
  constructor
  · intro he T _ _ _ p hp
    obtain ⟨i,f,hf⟩ := e.coordinate_complete hπ p hp
    rw [← hf,show e.coordinate hπ i x = 1 from congrFun he i,map_one]
  intro ht
  exact funext fun i => ht _ _ (e.coordinate_onto hπ i)

theorem system_bijective (h : Layer H) :
    Bijective ((e.system hπ).comp (commutator H).subtype) := by
  refine ⟨(MonoidHom.ker_eq_bot_iff _).mp (bot_unique ?_),e.system_onto hπ⟩
  intro x hx
  have hc : x.val ∈ center H := (e.system_kernel hπ h).le hx
  exact mem_bot.mpr (Subtype.ext (mem_bot.mp (h.derived_center.le ⟨x.property,hc⟩)))

noncomputable def product (h : Layer H) : commutator H ≃* e.Values :=
  MulEquiv.ofBijective _ (e.system_bijective hπ h)

include hπ in
theorem count [Finite H] :
    e.maps.length ≤ Nat.log 2 (Nat.card H) := by
  apply Nat.le_log_of_pow_le (by decide)
  have hu := Nat.card_le_card_of_surjective _ (e.system_onto hπ)
  have hv : 2 ^ e.maps.length ≤ Nat.card e.Values := by
    rw [Values,Nat.card_pi]
    calc
      _ = ∏ _ : e.Index, 2 := by simp [Index]
      _ ≤ _ := Finset.prod_le_prod fun _ _ => Finite.one_lt_card
  exact hv.trans (hu.trans (commutator H).card_le_card_group)

end GI.Height.Compute.Enumeration

