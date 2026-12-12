import MMSplit

/-! The layout hypotheses follow from an ordinary rooted tree
decomposition, with the ancestor order oriented from root to leaves. -/
namespace MaxMin
open Finset
variable {V N : Type} [DecidableEq V] [Fintype V] [Fintype N] [PartialOrder N]
variable {G : SimpleGraph V} {t : ℕ}

structure Rooted (G : SimpleGraph V) (N : Type) [PartialOrder N] (t : ℕ) where
  root : N
  first : ∀ x, root ≤ x
  ht : N → ℕ
  drop : ∀ ⦃x y⦄, x < y → ht y < ht x
  chain : ∀ ⦃x y z : N⦄, x ≤ z → y ≤ z → x ≤ y ∨ y ≤ x
  bag : N → Finset V
  width : ∀ x, (bag x).card ≤ t
  top : V → N
  occurs : ∀ v, v ∈ bag (top v)
  ancestor : ∀ ⦃v x⦄, v ∈ bag x → top v ≤ x
  interval : ∀ ⦃v x y⦄, top v ≤ x → x ≤ y → v ∈ bag y → v ∈ bag x
  witness : ∀ ⦃u v⦄, G.Adj u v → ∃ z, u ∈ bag z ∧ v ∈ bag z

namespace Rooted
variable (T : Rooted G N t)

def Child (x y : N) := x < y ∧ ∀ z < y, z ≤ x

omit [Fintype V] [DecidableEq V] in
theorem next {x y : N} (h : x < y) (T : Rooted G N t) :
    ∃ z, Child x z ∧ z ≤ y := by
  classical
  let P := univ.filter fun z => x < z ∧ z ≤ y
  obtain ⟨z,zp,m⟩ := exists_max_image P T.ht ⟨y,mem_filter.mpr ⟨mem_univ _,h,le_rfl⟩⟩
  obtain ⟨_,xz,zy⟩ := mem_filter.mp zp
  refine ⟨z,⟨xz,?_⟩,zy⟩
  intro a az
  by_contra ax
  have xa := (T.chain xz.le az.le).resolve_right ax
  have ap : a ∈ P := mem_filter.mpr
    ⟨mem_univ _,lt_of_le_not_ge xa ax,az.le.trans zy⟩
  exact (not_le_of_gt (T.drop az)) (m a ap)

omit [Fintype N] [Fintype V] [DecidableEq V] in
theorem boundary (x : N) {u v : V} (hu : x ≤ T.top u) (hv : ¬ x ≤ T.top v)
    (edge : G.Adj u v) : T.top v < x ∧ v ∈ T.bag x := by
  obtain ⟨z,uz,vz⟩ := T.witness edge
  have xz := hu.trans (T.ancestor uz)
  have vx := (T.chain xz (T.ancestor vz)).resolve_left hv
  exact ⟨lt_of_le_not_ge vx hv,T.interval vx xz vz⟩

noncomputable def layout : Layout G N t := by
  classical
  refine ⟨T.root,T.ht,T.bag,fun x => univ.filter (fun u => x ≤ T.top u),
    Child,T.width,?_,fun _ _ a => T.drop a.1,?_,?_,?_⟩
  · ext v; simp [T.first]
  · intro x u h notin
    have ne : x ≠ T.top u := fun e => notin (e.symm ▸ T.occurs u)
    obtain ⟨z,c,d⟩ := T.next (lt_of_le_of_ne (mem_filter.mp h).2 ne)
    exact ⟨z,c,mem_filter.mpr ⟨mem_univ _,d⟩⟩
  · intro x u hu v hv e
    exact (T.boundary x (mem_filter.mp hu).2
      (fun b => hv (mem_filter.mpr ⟨mem_univ _,b⟩)) e).2
  · intro x y c u hu v hv e
    obtain ⟨a,b⟩ := T.boundary y (mem_filter.mp hu).2
      (fun z => hv (mem_filter.mpr ⟨mem_univ _,z⟩)) e
    exact T.interval (c.2 _ a) c.1.le b

end Rooted
end MaxMin

