module

public import GIReduce.Graph.Rooted.Grid

@[expose] public section

/-!
# Local generators in a rectangular table

Use one slot for every ordered pair of flags. An entry for flags at
different old vertices is the identity. This avoids a variable-length
selection step while using at most the prescribed square of the flag count.
-/

noncomputable section

namespace GI.Graph.Rooted

variable {V : Type} {G : SimpleGraph V} {R : Set V} {k : ℕ}
    (K : Subgroup (Equiv.Perm (explored G R k)))

def twist (p : Flag G R k × Flag G R k) : (base K).ker := by
  classical
  exact if e : origin p.1 = origin p.2 then
    kernelFromFibers K (singleSwap (fun a : explored G R k => FlagsAt a)
      ⟨origin p.1,⟨p.1,rfl⟩,⟨p.2,e.symm⟩⟩) else 1

theorem twist_at (a : explored G R k) (f g : FlagsAt a) :
    twist K (f.val,g.val) = kernelFromFibers K
      (singleSwap (fun x : explored G R k => FlagsAt x) ⟨a,f,g⟩) := by
  classical
  rcases f with ⟨f,rfl⟩
  rcases g with ⟨g,hg⟩
  exact dite_eq_left hg.symm

private theorem single_here {I : Type} (B : I → Type) (a : I) (x y : B a)
    [DecidableEq (B a)] : singleSwap B ⟨a,x,y⟩ a = Equiv.swap x y := by
  classical
  unfold singleSwap
  rw [MonoidHom.mulSingle_apply,Pi.mulSingle_eq_same]
  congr 1
  exact Subsingleton.elim _ _

private theorem single_away {I : Type} (B : I → Type) {a b : I} (x y : B a)
    (ne : b ≠ a) : singleSwap B ⟨a,x,y⟩ b = 1 := by
  classical
  unfold singleSwap
  rw [MonoidHom.mulSingle_apply]
  exact Pi.mulSingle_eq_of_ne ne _

open scoped Classical in
theorem twist_flags (f g z : Flag G R k) :
    flags K (twist K (f,g)).val z =
      if origin f = origin g then Equiv.swap f g z else z := by
  classical
  by_cases eq : origin f = origin g
  · rw [ite_eq_left eq]
    let a := origin f
    let x : FlagsAt a := ⟨f,rfl⟩
    let y : FlagsAt a := ⟨g,eq.symm⟩
    rw [twist_at K a x y]
    let S := singleSwap (fun t : explored G R k => FlagsAt t) ⟨a,x,y⟩
    change flags K (kernelFromFibers K S).val z = _
    by_cases hz : origin z = a
    · let u : FlagsAt a := ⟨z,hz⟩
      have E : S a = Equiv.swap x y := single_here _ _ _ _
      rw [← kernelToFibers_apply (kernelFromFibers K S) a u,kernelToFrom,E]
      by_cases ex : z = f
      · rw [show u = x from Subtype.ext ex,Equiv.swap_apply_left,ex,Equiv.swap_apply_left]
      by_cases ey : z = g
      · rw [show u = y from Subtype.ext ey,Equiv.swap_apply_right,ey,Equiv.swap_apply_right]
      rw [Equiv.swap_apply_of_ne_of_ne (fun e => ex (congrArg Subtype.val e))
        (fun e => ey (congrArg Subtype.val e)),Equiv.swap_apply_of_ne_of_ne ex ey]
    · let u : FlagsAt (origin z) := ⟨z,rfl⟩
      have E : S (origin z) = 1 := single_away _ _ _ hz
      rw [← kernelToFibers_apply (kernelFromFibers K S) (origin z) u,kernelToFrom,E,
        Equiv.swap_apply_of_ne_of_ne (fun e => hz (congrArg origin e))
          (fun e => hz ((congrArg origin e).trans eq.symm))]
      rfl
  · have e : twist K (f,g) = 1 := dite_eq_right eq
    rw [e,ite_eq_right eq]
    rfl

def localSwaps [Finite V] (e : Flag G R k ≃ Fin (Nat.card (Flag G R k))) :
    Generators (base K).ker where
  elems := (List.ofFn (square e).symm).map (twist K)
  spans := by
    apply top_unique
    rw [← (kernelGenerators K).spans]
    apply Subgroup.closure_mono
    intro g hg
    change g ∈ ((elements _).map (singleSwap _)).map (kernelFromFibers K) at hg
    obtain ⟨_,ht,rfl⟩ := List.mem_map.mp hg
    obtain ⟨⟨a,x,y⟩,_,rfl⟩ := List.mem_map.mp ht
    exact List.mem_map.mpr ⟨(x.val,y.val),List.mem_ofFn.mpr ((square e).symm.surjective _),
      twist_at K a x y⟩

theorem localSwaps_length [Finite V] (e : Flag G R k ≃ Fin (Nat.card (Flag G R k))) :
    (localSwaps K e).elems.length = Nat.card (Flag G R k) * Nat.card (Flag G R k) := by
  rw [localSwaps,List.length_map,List.length_ofFn,Nat.card_prod]

end GI.Graph.Rooted
