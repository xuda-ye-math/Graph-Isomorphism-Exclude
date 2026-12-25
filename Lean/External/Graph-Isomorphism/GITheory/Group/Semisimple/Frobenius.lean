module

public import GITheory.Group.Semisimple.Exceptions

@[expose] public section

/-!
# A lower bound from an abelian root subgroup

Suppose a nontrivial abelian subgroup acts on a finite set. Suppose
also that a family of normalizing permutations induces automorphisms
on the subgroup whose pairwise quotients fix only the identity. There
must be strictly fewer such permutations than points.

No complement is needed. In particular, central extensions of the
group of scalars do not affect this estimate.
-/

namespace GI

namespace RootAction

variable {A X I : Type*} [CommGroup A] [Finite A] [MulAction A X]

/-- Two normalizers agreeing at a point and at another point in its
orbit cannot induce automorphisms with fixed-point-free quotient. -/
private theorem separate (s t : MulAut A) (p q : Equiv.Perm X)
    (hp : ∀ a x, p (a • x) = s a • p x)
    (hq : ∀ a x, q (a • x) = t a • q x)
    (hs : ∀ a, s a = t a → a = 1)
    {x : X} (hx : p x = q x) {b : A} (hb : p (b • x) = q (b • x)) :
    b • x = x := by
  let f (a : A) := t.symm (s a) / a
  have hf : Function.Injective f := by
    intro a c h
    have he : t.symm (s a) / t.symm (s c) = a / c := by
      rw [div_eq_div_iff_mul_eq_mul]
      rw [mul_comm a]
      exact div_eq_div_iff_mul_eq_mul.mp h
    rw [← map_div, ← map_div] at he
    have he' := congrArg t he
    rw [MulEquiv.apply_symm_apply] at he'
    exact div_eq_one.mp (hs _ he')
  have hfix (a : A) (ha : p (a • x) = q (a • x)) : f a • x = x := by
    apply q.injective
    rw [hq, show t (f a) = s a / t a by simp [f], div_eq_mul_inv, mul_comm,
      mul_smul, inv_smul_eq_iff, ← hq, ← hx, ← hp]
    exact ha
  let K := MulAction.stabilizer A x
  have hK (a : K) : f a ∈ K := by
    have ha : (a : A) • x = x := MulAction.mem_stabilizer_iff.mp a.property
    exact MulAction.mem_stabilizer_iff.mpr (hfix _ (by rw [ha,hx]))
  have hi : Function.Injective (fun a : K => (⟨f a, hK a⟩ : K)) :=
    fun _ _ he => Subtype.ext (hf (congrArg Subtype.val he))
  obtain ⟨a,ha⟩ := Finite.surjective_of_injective hi
    ⟨f b, MulAction.mem_stabilizer_iff.mpr (hfix b hb)⟩
  rw [← hf (show f a = f b from congrArg Subtype.val ha)]
  exact MulAction.mem_stabilizer_iff.mp a.property

omit [Finite A] in
private theorem representatives (A X : Type*) [Group A] [MulAction A X] :
    ∃ r : X → X, (∀ x, r x ∈ MulAction.orbit A x) ∧
      (∀ a : A, ∀ x, r (a • x) = r x) := by
  let q : X → Quotient (MulAction.orbitRel A X) := Quotient.mk _
  refine ⟨fun x => (q x).out, fun x => ?_, fun a x => ?_⟩
  · exact MulAction.orbitRel_apply.mp (Quotient.exact (q x).out_eq)
  · exact congrArg Quotient.out (show q (a • x) = q x from Quotient.sound
      (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨a,rfl⟩)))

/-- Moving a second point in one orbit, after normalizing each first
image to an orbit representative, distinguishes all the normalizers. -/
theorem card_lt [Finite X] [Finite I] (s : I → MulAut A) (p : I → Equiv.Perm X)
    (hp : ∀ i a x, p i (a • x) = s i a • p i x)
    (hs : ∀ i j, i ≠ j → ∀ a, s i a = s j a → a = 1)
    {b : A} {x : X} (hb : b • x ≠ x) : Nat.card I < Nat.card X := by
  classical
  obtain ⟨r,hr,hr'⟩ := representatives A X
  choose a ha using fun i => MulAction.mem_orbit_iff.mp (hr (p i x))
  let q (i : I) := (p i).trans (MulAction.toPerm (a i))
  have hx (i : I) : q i x = r (p i x) := ha i
  have hq (i : I) (c : A) (y : X) : q i (c • y) = s i c • q i y := by
    change a i • p i (c • y) = s i c • a i • p i y
    rw [hp, ← mul_smul, mul_comm, mul_smul]
  have hrid (y : X) : r (r y) = r y := by
    obtain ⟨c,hc⟩ := MulAction.mem_orbit_iff.mp (hr y)
    exact (congrArg r hc).symm.trans (hr' c y)
  let f (i : I) := q i (b • x)
  have hfr (i : I) : r (f i) = q i x := by
    dsimp [f]
    rw [hq,hr',hx,hrid]
  let := Fintype.ofFinite I
  let := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_injective_of_notMem f _ (b := r x)
  · rintro ⟨i,hi⟩
    have he := hfr i
    rw [hi,hrid] at he
    exact hb ((q i).injective (hi.trans he))
  · intro i j hij
    by_contra hn
    have he : q i x = q j x := (hfr i).symm.trans ((congrArg r hij).trans (hfr j))
    exact hb (separate _ _ _ _ (hq i) (hq j) (hs i j hn) he hij)

end RootAction

/-- The bound applies to abstract group elements, including elements
which act by scalars only after passage to a central quotient. -/
theorem EmbedsSym.root_lt {T A I : Type*} [Group T] [CommGroup A] [Finite A]
    [Nontrivial A] [Finite I] {d : ℕ} (h : EmbedsSym d T)
    (u : A →* T) (hu : Function.Injective u) (s : I → MulAut A) (t : I → T)
    (ht : ∀ i a, t i * u a = u (s i a) * t i)
    (hs : ∀ i j, i ≠ j → ∀ a, s i a = s j a → a = 1) : Nat.card I < d := by
  obtain ⟨p,hi⟩ := h
  let := MulAction.compHom (Fin d) (p.comp u)
  obtain ⟨b,hb⟩ := exists_ne (1 : A)
  have hex : ∃ x : Fin d, b • x ≠ x := by
    by_contra! hn
    apply hb
    apply (hi.comp hu)
    change p (u b) = p (u 1)
    rw [map_one,map_one]
    exact Equiv.Perm.ext hn
  obtain ⟨x,hx⟩ := hex
  rw [← Nat.card_fin d]
  apply RootAction.card_lt s (fun i => p (t i)) _ hs hx
  intro i a y
  have he := congrArg p (ht i a)
  rw [map_mul,map_mul] at he
  exact DFunLike.congr_fun he y

end GI
