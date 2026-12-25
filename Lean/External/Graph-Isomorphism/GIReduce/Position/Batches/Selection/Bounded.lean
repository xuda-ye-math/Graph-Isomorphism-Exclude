module

public import GIReduce.Position.Batches.Selection.Sylow
public import GIReduce.Position.Batches.Selection.Assemble
public import GIReduce.Position.Batches.SubgroupScan

@[expose] public section

/-!
# Flags from any bounded perfect image

Only the image and then its simple quotient are listed. Membership in
the two preimages uses the computed quotient presentation and the Sylow
generators. The potentially much larger domain is handled by sifting.
-/

namespace GI.Position.Batches.Selection

section
variable {G T : Type*} [Group G] [Finite G] [Group.IsPerfect G]
  (s : List G) (hs : listGroup s = ⊤)
  [Group T] [DecidableEq T] [Fintype T] [IsSimpleGroup T]
  (q : G →* T) (hq : Function.Surjective q) (xs : List T) (hx : ∀ x, x ∈ xs)
  {cap : ℕ} (hc : Nat.card T ≤ cap)

def simpleFlag : Supplied G cap :=
  let p := Nat.minFac (Fintype.card T)
  let _ := Group.IsPerfect.ofSurjective hq
  let _ : Fact p.Prime := ⟨Nat.minFac_prime (Fintype.one_lt_card.ne')⟩
  let C := Scan.sylowClass p xs hx (by rw [Nat.card_eq_fintype_card]; exact Nat.minFac_dvd _)
  let F := C.pull q hq (Group.IsPerfect.not_isMulCommutative _)
  let a := fun g => decide (q g = 1)
  let us := elements (Scan.pgens p xs)
  let b := fun g => decide (q g ∈ us)
  have ha : ∀ g, a g ↔ g ∈ F.K := fun _ => decide_eq_true_iff.trans MonoidHom.mem_ker.symm
  have hb : ∀ g, b g ↔ g ∈ F.V := fun g =>
    decide_eq_true_iff.trans (listed (Scan.pgens p xs) (q g))
  have hk : F.K.index ≤ cap := by
    change q.ker.index ≤ cap
    rw [Subgroup.index_eq_card,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective q hq).toEquiv]
    exact hc
  have hv : F.V.index ≤ cap := by
    change (C.U.comap q).index ≤ cap
    rw [Subgroup.index_comap_of_surjective _ hq]
    exact (Nat.le_mul_of_pos_right _ Nat.card_pos).trans (C.U.index_mul_card.le.trans hc)
  ⟨F,smallGenerators F.K a ha s cap,smallGenerators F.V b hb s cap,
    (smallGenerators_spec _ a ha _ _ hs hk).1,(smallGenerators_spec _ b hb _ _ hs hv).1,hv⟩

end

variable {G T : Type*} [Group G] [Finite G] [Group.IsPerfect G]
  (s : List G) (hs : listGroup s = ⊤) [Group T] [DecidableEq T]
  (p : G →* T) (hn : Nontrivial p.range) {cap : ℕ} (hc : Nat.card p.range ≤ cap)

def bounded : Supplied G cap :=
  let _ := hn
  let _ : Finite p.range := Finite.of_surjective _ p.rangeRestrict_surjective
  let r := s.map p.rangeRestrict
  have hr : listGroup r = ⊤ := by
    rw [show r = _ from rfl,listGroup_map,hs,Subgroup.map_top_of_surjective _
      p.rangeRestrict_surjective]
  let belongs := fun x : p.range => decide (x = 1)
  have hb : ∀ x, belongs x ↔ x ∈ (⊥ : Subgroup p.range) :=
    fun _ => decide_eq_true_iff.trans Subgroup.mem_bot.symm
  let xs := tails ⊥ belongs hb r cap
  have hx : ∀ x, x ∈ xs := by
    intro x
    obtain ⟨y,hy,he⟩ := (tails_spec ⊥ belongs hb r cap hr (by
      rw [Subgroup.index_bot]; exact hc)).2 x
    rw [Subgroup.mem_bot,mul_inv_eq_one] at he
    exact he.symm ▸ hy
  let _ := Fintype.ofList _ hx
  let B := Scan.kernel xs
  let _ : B.Normal := Scan.normal xs hx
  let _ : IsSimpleGroup (p.range ⧸ B) := Scan.simple xs hx
  let ks := elements (Scan.seek xs)
  let _ : DecidableEq (p.range ⧸ B) :=
    cosetEq B (fun x => decide (x ∈ ks)) fun x =>
      decide_eq_true_iff.trans (listed (Scan.seek xs) x)
  let q := QuotientGroup.mk' B
  let ys := xs.map q
  have hq := QuotientGroup.mk'_surjective B
  have hy : ∀ y, y ∈ ys := by
    intro y
    obtain ⟨x,rfl⟩ := hq y
    exact List.mem_map_of_mem (hx x)
  let _ := Fintype.ofList _ hy
  simpleFlag s hs (q.comp p.rangeRestrict) (hq.comp p.rangeRestrict_surjective) ys hy
    ((Nat.card_le_card_of_surjective _ hq).trans hc)

end GI.Position.Batches.Selection
