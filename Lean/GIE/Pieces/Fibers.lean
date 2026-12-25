module

public import GIE.Pieces.Paste

@[expose] public section

/-! # Bijections within repeated boundaries assemble into a single matching -/

noncomputable section
namespace GIE.Pieces.Cut

open GI GI.FiniteAlgebra.Transport GIE.Boundary GIE.Closure Equiv

variable {n b m : ℕ}

variable {A B : Cut n} {p q : Maps n} {x y i j : Fin n}

abbrev Family (A : Cut n) (i : Fin n) := {x // A.first x ∧ A.rim x = A.rim i}

def Fits (A B : Cut n) (p : Maps n) (i j : Fin n) :=
  ∃ f, (A.child i).Iso (B.child j) f ∧ ∀ x, B.rim j x → f x = p x

def Matching (A B : Cut n) (p : Maps n) (i j : Fin n) :=
  ∃ e : A.Family i ≃ B.Family j, ∀ x, A.Fits B p x.val (e x).val

theorem family {U V : Mark n} {F G : Fin n → Mark n} (e : Maps n)
    (h : MapsTo U V e) (q : ∀ y, V y → MapsTo (F (e y)) (G y) p)
    (w : MapsTo (F i) (G j) p) (y : Fin n) :
    U (e y) ∧ F (e y) = F i ↔ V y ∧ G y = G j := by
  rw [h]
  apply and_congr_right
  intro v
  constructor
  · intro eq
    exact funext fun x => propext (((q y v x).symm.trans (by rw [eq])).trans (w x))
  · intro eq
    ext x
    obtain ⟨z,rfl⟩ := p.surjective x
    rw [q y v,w,eq]

theorem Transport.matching (h : Transport A B p) (w : MapsTo (A.rim i) (B.rim j) p) :
    ∃ e : A.Family i ≃ B.Family j, ∀ x, (A.child x.val).Iso (B.child (e x).val) p := by
  obtain ⟨u,d,c⟩ := h.permute
  let e : B.Family j ≃ A.Family i :=
    u.subtypeEquiv (fun y => (family (F := A.rim) (G := B.rim) u d
      (fun y v => (c y v).mark) w y).symm)
  refine ⟨e.symm,fun x => ?_⟩
  obtain ⟨y,rfl⟩ := e.surjective x
  rw [Equiv.symm_apply_apply]
  exact c y y.2.1

/-- All boundary fibers are indexed on the target side, even when their
source representatives were chosen using a different vertex numbering. -/
theorem together (u : Maps n) (v : MapsTo A.first B.first u)
    (w : ∀ j, B.first j → MapsTo (A.rim (u j)) (B.rim j) p)
    (c : ∀ j, B.first j → Matching A B p (u j) j) :
    ∃ e : Subtype A.first ≃ Subtype B.first, ∀ i : Subtype A.first, Fits A B p i (e i) := by
  let f (x : Subtype A.first) := A.rim x ∘ p
  let g (x : Subtype B.first) := B.rim x
  have eq (x : Fin n) (h : B.first x) : A.rim (u x) ∘ p = B.rim x :=
    funext fun y => propext (w x h y)
  have fiber (D : Mark n) : ∃ e : {x // f x = D} ≃ {x // g x = D},
      ∀ z, Fits A B p z.val.val (e z).val.val := by
    by_cases t : ∃ j : Subtype B.first, g j = D
    · obtain ⟨j,rfl⟩ := t
      obtain ⟨l,hl⟩ := c j j.2
      have conv (x : Fin n) : A.rim x ∘ p = B.rim j ↔ A.rim x = A.rim (u j) := by
        rw [← eq j j.2]
        exact ⟨fun a => funext fun z => by
          obtain ⟨b,rfl⟩ := p.surjective z
          exact congrFun a b,fun a => by rw [a]⟩
      let r : {x // f x = g j} ≃ A.Family (u j) :=
        ⟨fun z => ⟨z.1,z.1.2,(conv _).mp z.2⟩,fun y => ⟨⟨_,y.2.1⟩,(conv _).mpr y.2.2⟩,
          fun _ => rfl,fun _ => rfl⟩
      let s : B.Family j ≃ {x // g x = g j} :=
        ⟨fun y => ⟨⟨_,y.2.1⟩,y.2.2⟩,fun z => ⟨z.1,z.1.2,z.2⟩,fun _ => rfl,fun _ => rfl⟩
      exact ⟨(r.trans l).trans s,fun x => hl (r x)⟩
    · have a (x : {x // f x = D}) : False := by
        obtain ⟨y,hy⟩ := u.surjective x.1
        have l : B.first y := (v _).mp (hy.symm ▸ x.1.2)
        exact t ⟨⟨y,l⟩,(eq y l).symm.trans (by rw [hy]; exact x.2)⟩
      have z (x : {x // g x = D}) := t ⟨_,x.2⟩
      exact ⟨⟨fun x => (a x).elim,fun x => (z x).elim,
        fun x => (a x).elim,fun x => (z x).elim⟩,fun x => (a x).elim⟩
  choose E hE using fiber
  exact ⟨Equiv.ofFiberEquiv E,fun i => by rw [Equiv.ofFiberEquiv_apply]; exact hE (f i) ⟨i,rfl⟩⟩

theorem patch (base : OnCore A B p) (u : Maps n) (v : MapsTo A.first B.first u)
    (w : ∀ j, B.first j → MapsTo (A.rim (u j)) (B.rim j) p)
    (c : ∀ j, B.first j → Matching A B p (u j) j) : Nonempty (Patch A B p) := by
  obtain ⟨e,h⟩ := together u v w c
  obtain ⟨g,d,s⟩ := extend e.symm
  have align (j : Fin n) (a : B.first j) : Fits A B p (g j) j := by
    have t := h (e.symm ⟨j,a⟩)
    rw [Equiv.apply_symm_apply] at t
    rw [show g j = _ from s ⟨j,a⟩]
    exact t
  have f (j : Fin n) : ∃ q : Maps n, B.first j →
      (A.child (g j)).Iso (B.child j) q ∧ ∀ x, B.rim j x → q x = p x := by
    by_cases a : B.first j
    · obtain ⟨q,z⟩ := align j a
      exact ⟨q,fun _ => z⟩
    · exact ⟨1,fun h => (a h).elim⟩
  choose q r using f
  exact ⟨⟨base,g,d,q,fun j a => (r j a).1,fun j a => (r j a).2⟩⟩

end GIE.Pieces.Cut
