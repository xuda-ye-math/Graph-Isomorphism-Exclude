module

public import GIE.Descent.Local

@[expose] public section

/-! # A faithful description of child cosets using only occupied fibers -/

noncomputable section
namespace GIE.Descent

open GI GIE.Labels GI.FiniteAlgebra.Transport Equiv
open GIE.Records (Weighted)

variable {b : ℕ} {R J : Subgroup (Map b)} {f g : Map b}
  {X Y Z : List (Row b)}

open GIE.Tuples (Tuple rename)

variable {P : Subgroup (Map b)}

namespace Stamp

variable (s : Stamp R)

def pin (i : Slot X) (t : Fin s.u) : Fin ((X.length+1)*s.u) := finProdFinEquiv (i,t)

def copy (i : Slot X) : Tuple s.k s.u ↪ Tuple s.k ((X.length+1)*s.u) :=
  ⟨relabel (s.pin i),relabel_inj (fun _ _ h => (Prod.mk.inj (finProdFinEquiv.injective h)).2)⟩

def entry (X : List (Row b)) (x : Map b) :=
  fun t => s.pin (idx R X x) ((s.ρ (coord R X x))⁻¹ t)

def code (X : List (Row b)) (x : Map b) : Tuples.Raw (X.length+1) s.k ((X.length+1)*s.u) :=
  (idx R X x,s.Z.map (relabel (s.entry X x)))

def symbol (X : List (Row b)) (x : Map b) := Tuples.key (s.code X x)

theorem parts (X : List (Row b)) (x : Map b) :
    s.symbol X x =
      (idx R X x,(s.shift (coord R X x) s.Z.toFinset).map (s.copy (idx R X x))) := by
  refine Prod.ext rfl ?_
  rw [shift,Finset.map_map]
  ext t
  simp only [symbol,Tuples.key,code,List.mem_toFinset,List.mem_map,Finset.mem_map]
  apply exists_congr
  intro y
  have m : s.copy (idx R X x) (rename (s.ρ (coord R X x))⁻¹ y) =
      relabel (s.entry X x) y :=
    relabel_comp _ _ _
  exact and_congr_right fun _ => Eq.to_iff (congrArg (· = t) m.symm)

theorem correct (a : Used R X f) (d : Used R X g) :
    s.symbol X f = s.symbol X g ↔ RightSet s.fixes f = RightSet s.fixes g := by
  rw [parts,parts,Prod.mk.injEq,cosets]
  have e (p : idx R X f = idx R X g) :
      (s.shift (coord R X f) s.Z.toFinset).map (s.copy (idx R X f)) =
        (s.shift (coord R X g) s.Z.toFinset).map (s.copy (idx R X g)) ↔ f*g⁻¹ ∈ s.fixes := by
    rw [p,(Finset.map_injective _).eq_iff,same,a.coord_val,d.coord_val,p]
    simp [mul_assoc]
  exact ⟨fun h => (e h.1).mp h.2,fun h => by
    have p := idx_eq ((cosets R f g).mpr (s.le h)) X
    exact ⟨p,(e p).mpr h⟩⟩

theorem equivariant (a : Used R X f) (p : Base R X P) (z : P) :
    Tuples.action (marker p z) (letters s p z) (s.symbol X f) = s.symbol X (f*z.val) := by
  refine Prod.ext (a.map_idx z.val) ?_
  change (s.Z.map (relabel (s.entry X f))).toFinset.map
    (rename (letters s p z)⁻¹).toEmbedding =
      (s.Z.map (relabel (s.entry X (f*z.val)))).toFinset
  have m (t : Fin s.u) : (letters s p z)⁻¹ (s.entry X f t) = s.entry X (f*z.val) t := by
    change carry (X := X) s z.val (finProdFinEquiv (_, _)) = _
    rw [carry_at,a.map_idx]
    simp [entry,pin,a.map_coord p.live (p.stable z)]
  have h (x : Tuple s.k s.u) :
      rename (letters s p z)⁻¹ (relabel (s.entry X f) x) =
      relabel (s.entry X (f*z.val)) x := by
    apply Subtype.ext
    simp [rename,relabel,Function.comp_def]
    exact fun a _ => m a
  ext t
  simp only [Finset.mem_map,List.mem_toFinset,List.mem_map,Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨_,⟨x,u,rfl⟩,rfl⟩
    exact ⟨x,u,(h x).symm⟩
  · rintro ⟨x,u,rfl⟩
    exact ⟨_,⟨x,u,rfl⟩,h x⟩

end Stamp

end GIE.Descent
