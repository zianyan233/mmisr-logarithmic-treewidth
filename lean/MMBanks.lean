import MMGroups

/-! Banks drawn from separated component blocks. The stock is chosen
before the unknown independent set U is quantified. -/
namespace MaxMin
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}

noncomputable def free (G : SimpleGraph V) (Y A : Finset V) :=
  univ \ (Y ∪ neighbors G A)

theorem rest {U Y A : Finset V} (i : IsInd G U) (s : U ∩ Y = A) :
    U \ Y ⊆ free G Y A := by
  intro x hx
  obtain ⟨u,n⟩ := mem_sdiff.mp hx
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  intro hx
  rcases mem_union.mp hx with m|m
  · exact n m
  · obtain ⟨y,hy,e⟩ := mem_neighbors.mp m
    rw [← s] at hy
    exact i u (mem_inter.mp hy).1 e

def lengthQuota (r : ℕ) := 4*r+2
def mass (r p t : ℕ) := 2 * lengthQuota r * (p+2*t)

structure Banks (G : SimpleGraph V) (p q r : ℕ) (Y A Z : Finset V)
    (B : Finset (Desc G)) : Prop where
  size : B.card ≤ 2*r+1
  walls : ∀ x ∈ B, x.wall = ∅
  useful : ∀ U : Finset V, U.card ≤ 2*p → U ∩ Y = A → (U ∩ (Z \ Y)).card ≤ q →
      ∃ a ∈ B, a.Covers p q U

variable {Y A Z W : Finset V} {r p q t : ℕ}

theorem stock_charge {X : Cut G} (wall : X.wall = Y ∪ Z) (w : W ⊆ free G Y A)
    {D : Finset (Finset V)} (d : D ⊆ X.parts)
    {B U : Finset V} (b : B ⊆ W ∩ D.biUnion id) (tr : U ∩ Y = A) :
    U ∩ neighbors G B ⊆ (U ∩ (Z \ Y)) ∪ (U ∩ D.biUnion id) := by
  intro x hx
  obtain ⟨u,n⟩ := mem_inter.mp hx
  obtain ⟨y,hy,e⟩ := mem_neighbors.mp n
  obtain ⟨wy,yd⟩ := mem_inter.mp (b hy)
  obtain ⟨C,c,yc⟩ := mem_biUnion.mp yd
  have ny : x ∉ Y := by
    intro h
    have m : x ∈ A := tr ▸ mem_inter.mpr ⟨u,h⟩
    exact (mem_sdiff.mp (w wy)).2
      (mem_union_right _ (mem_neighbors.mpr ⟨x,m,e.symm⟩))
  by_cases xc : x ∈ C
  · exact mem_union_right _ (mem_inter.mpr ⟨u, mem_biUnion.mpr ⟨C,c,xc⟩⟩)
  have m := X.fringe (d c) yc xc e.symm
  rw [wall] at m
  exact mem_union_left _ (mem_inter.mpr ⟨u, mem_sdiff.mpr ⟨(mem_union.mp m).resolve_left ny,ny⟩⟩)

theorem provision (positive : 0 < p) (bound : p < r*(q+1))
    (w : W ⊆ free G Y A) (i : IsInd G W) (c : W.card = mass r p t)
    (z : Z.card ≤ 2*lengthQuota r*t) (s : Balanced G W univ Z (p+2*t)) :
    ∃ B, Banks G p q r Y A Z B := by
  classical
  let X := components G (Y ∪ Z)
  have wall : X.wall = Y ∪ Z := rfl
  have cap : ∀ C ∈ X.parts, (W ∩ C).card ≤ p+2*t :=
    fun _ hc => s.after Y hc _ (Subset.refl _) (i.mono inter_subset_left)
  have sub : W ∩ X.wall ⊆ Z := by
    intro x hx
    obtain ⟨a,b⟩ := mem_inter.mp hx
    rw [wall] at b
    exact (mem_union.mp b).resolve_left fun h => (mem_sdiff.mp (w a)).2 (mem_union_left _ h)
  have enough : (2*r+1)*(2*(p+2*t)) + (W ∩ X.wall).card ≤ W.card := by
    have ans := (card_le_card sub).trans z
    rw [c]
    unfold mass lengthQuota at *
    nlinarith
  obtain ⟨F,fc,fd,fu⟩ := X.stock positive (by omega) W cap enough
  have pools : ∀ D ∈ F, ∃ P ⊆ W ∩ D.biUnion id, P.card = p :=
    fun D h => exists_subset_card_eq (fu D h).2
  let pick (D : Finset (Finset V)) : Finset V :=
    if h : D ∈ F then (pools D h).choose else ∅
  let offer (D : Finset (Finset V)) : Desc G := .bank (pick D)
  refine ⟨F.image offer,card_image_le.trans fc.le,?_,?_⟩
  · intro x hx
    obtain ⟨_,_,rfl⟩ := mem_image.mp hx
    rfl
  intro U hi tr small
  have weight : U.card < F.card * (q+1) := by rw [fc]; nlinarith
  obtain ⟨D,d,a⟩ := Cut.cheap (fun D hd => (fu D hd).1) fd U weight
  have spec : pick D ⊆ W ∩ D.biUnion id ∧ (pick D).card = p := by
    simp only [pick,dif_pos d]
    exact (pools D d).choose_spec
  have h := stock_charge wall w (fu D d).1 spec.1 tr
  have l := (card_le_card h).trans (card_union_le _ _)
  exact ⟨offer D,mem_image_of_mem _ d,⟨i.mono (spec.1.trans inter_subset_left),spec.2.ge⟩,
    show (U ∩ neighbors G (pick D)).card ≤ 2*q by omega⟩

end MaxMin

