module

public import GIE.Routes.Clean

@[expose] public section

/-! # Selecting initial arms by a matching and minimizing their total charge -/

noncomputable section
namespace GIE.Routes

open Finset GIE.Flow GIE.Packing GIE.Density
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {A B D U : Finset V} {x y z : V}
variable {M : Finset (Finset V)}
variable {I : Type} {a : I ↪ V} {f : I → Line G} {i j r : I} {p q : Line G}
variable [Fintype I]

variable [DecidableEq V] {k : ℕ}

theorem Optimal.many (s : Optimal U M a f) (w : Thick G U k M)
    (n : Fintype.card I = k) : k ≤ 2 * (univ.filter (clean f)).card := by
  let T := univ.filter (clean f)
  have h (j : ↥(univ \ T)) := s.associate w n j.val (by
    have := (mem_sdiff.mp j.property).2
    simpa only [T,mem_filter,mem_univ,true_and] using this)
  choose b hb using h
  let g : ↥(univ \ T) → ↥T := fun j => ⟨b j,mem_filter.mpr ⟨mem_univ _,(hb j).1⟩⟩
  have inj : Function.Injective g := by
    intro x y e
    have t : b x = b y := congrArg Subtype.val e
    apply Subtype.ext
    exact s.unique (Line.prior_unique w.toBags (s.path x.val).bag (s.path y.val).bag
      (t ▸ (hb x).2) (hb y).2)
  have c := Fintype.card_le_of_injective g inj
  rw [Fintype.card_coe,Fintype.card_coe,card_sdiff_of_subset (subset_univ _),card_univ,n] at c
  change k ≤ 2 * T.card
  omega

theorem initial [Fintype V] (s : Cohesive G U k) (w : Thick G U k M)
    (ha : ∀ i, a i ∈ U) (n : Fintype.card I = k) :
    ∃ f : I → Line G, Optimal U M a f := by
  obtain ⟨d,l⟩ := assign (fun _ : I => M) (fun _ => by rw [n]; have := w.order; omega)
  choose v b using fun i => w.nonempty _ (l i)
  have iv : Function.Injective v := by
    intro i j e
    exact d.injective (w.unique (l i) (l j) (b i) (e ▸ b j))
  let X := univ.image a
  let Y := univ.image v
  have hx (i) : a i ∈ X := mem_image_of_mem _ (mem_univ _)
  have xt : X.card = k := by rw [show X = _ from rfl,card_image_of_injective _ a.injective,card_univ,n]
  have yt : Y.card = k := by rw [show Y = _ from rfl,card_image_of_injective _ iv,card_univ,n]
  obtain ⟨m⟩ := (s.link (X := X) (Y := Y) (image_subset_iff.mpr fun i _ => ha i)
    (image_subset_iff.mpr fun i _ => w.sub _ (l i) (b i)) (xt.trans yt.symm) xt.le).matching
  have reaches (i : I) : ∃ j, v j ∈ m.trail (a i) := by
    obtain ⟨y,r,u⟩ := m.arrives (hx i)
    obtain ⟨j,_,rfl⟩ := mem_image.mp r
    exact ⟨j,m.mem.mpr u⟩
  choose j hj using reaches
  choose p hp using fun i => m.inside (G := G) (fun _ _ h => h.2.2) (hj i)
  let f (i : I) : Line G := ⟨a i,v (j i),p i,d (j i)⟩
  apply minimize (f := f)
  constructor
  · exact fun i => ⟨rfl,fun x t => m.along (ha i) (fun _ _ h => h.2.1) (hp i x t),l _,b _⟩
  · intro i r e
    have z := disjoint_left.mp (m.disjoint (hx i) (hx r) (a.injective.ne e))
    exact ⟨fun t => z (hj i) (d.injective t ▸ hj r),fun x u t => z (hp i x u) (hp r x t)⟩

end GIE.Routes
