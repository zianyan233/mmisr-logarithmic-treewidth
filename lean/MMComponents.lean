import MMBase

/-! Finite connected components by closure within the surviving universe. -/
namespace MaxMin
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}

def ClosedIn (G : SimpleGraph V) (U P : Finset V) : Prop :=
  ∀ ⦃x⦄, x ∈ U → x ∈ P → ∀ ⦃y⦄, y ∈ U → G.Adj x y → y ∈ P

def Whole (G : SimpleGraph V) (C : Finset V) : Prop :=
  ∀ P, ClosedIn G C P → ∀ ⦃x⦄, x ∈ C → x ∈ P → C ⊆ P

noncomputable def piece (G : SimpleGraph V) (U : Finset V) (x : V) : Finset V := by
  classical
  exact U.filter fun y => ∀ P, ClosedIn G U P → x ∈ P → y ∈ P

variable {U P : Finset V} {x y : V}

omit [Fintype V] [DecidableEq V] in
theorem mem_piece : y ∈ piece G U x ↔ y ∈ U ∧ ∀ Q, ClosedIn G U Q → x ∈ Q → y ∈ Q := by
  classical
  simp only [piece,mem_filter]

omit [Fintype V] [DecidableEq V] in
theorem piece_self (G : SimpleGraph V) (xU : x ∈ U) : x ∈ piece G U x :=
  mem_piece.mpr ⟨xU,fun _ _ h => h⟩

omit [Fintype V] [DecidableEq V] in
theorem piece_closed (G : SimpleGraph V) (U : Finset V) (x : V) : ClosedIn G U (piece G U x) := by
  intro a ha h b hb edge
  exact mem_piece.mpr ⟨hb,fun Q c m => c ha ((mem_piece.mp h).2 Q c m) hb edge⟩

omit [Fintype V] in
theorem piece_eq (xU : x ∈ U) (m : y ∈ piece G U x) : piece G U y = piece G U x := by
  have yU := (mem_piece.mp m).1
  have b : x ∈ piece G U y := by
    by_contra bad
    have closed : ClosedIn G U (U \ piece G U y) := by
      intro a ha h b hb e
      exact mem_sdiff.mpr ⟨hb,fun z => (mem_sdiff.mp h).2 (piece_closed G U y hb z ha e.symm)⟩
    have h := (mem_piece.mp m).2 _ closed (mem_sdiff.mpr ⟨xU,bad⟩)
    exact (mem_sdiff.mp h).2 (piece_self G yU)
  exact Subset.antisymm
    (fun _ h => (mem_piece.mp h).2 _ (piece_closed G U x) m)
    (fun _ h => (mem_piece.mp h).2 _ (piece_closed G U y) b)

omit [Fintype V] in
theorem piece_whole (G : SimpleGraph V) (xU : x ∈ U) : Whole G (piece G U x) := by
  intro P h a ha hp b hb
  have cl : ClosedIn G U (piece G U x ∩ P) := by
    intro c hc c' d hd e
    obtain ⟨z,w⟩ := mem_inter.mp c'
    have dz := piece_closed G U x hc z hd e
    exact mem_inter.mpr ⟨dz,h z w dz e⟩
  have ea := piece_eq xU ha
  rw [← ea] at hb
  exact (mem_inter.mp ((mem_piece.mp hb).2 _ cl (mem_inter.mpr ⟨ha,hp⟩))).2

noncomputable def components (G : SimpleGraph V) (B : Finset V) : Cut G where
  wall := B
  parts := (univ \ B).image (piece G (univ \ B))
  away := by
    intro C hc x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hc
    exact (mem_sdiff.mp (mem_piece.mp hx).1).2
  unique := by
    intro x hx
    have m : x ∈ univ \ B := mem_sdiff.mpr ⟨mem_univ _,hx⟩
    refine ⟨piece G (univ \ B) x, ⟨mem_image_of_mem _ m,piece_self G m⟩,?_⟩
    rintro C ⟨hc,u⟩
    obtain ⟨a,h,rfl⟩ := mem_image.mp hc
    exact (piece_eq h u).symm
  fringe := by
    intro C hc x hx y hy edge
    obtain ⟨a,_,rfl⟩ := mem_image.mp hc
    by_contra z
    exact hy (piece_closed G _ a (mem_piece.mp hx).1 hx (mem_sdiff.mpr ⟨mem_univ _,z⟩) edge)

theorem components_whole {B C : Finset V} (h : C ∈ (components G B).parts) : Whole G C := by
  obtain ⟨a,m,rfl⟩ := mem_image.mp h
  exact piece_whole G m

end MaxMin

