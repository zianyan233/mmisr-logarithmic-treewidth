import MMBase

/-! Maximum extensions and the componentwise exchange that makes hub bridges work. -/
namespace MaxMin
open Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

structure Opt (G : SimpleGraph V) (R X T D : Finset V) : Prop where
  ind : IsInd G D
  inDom : D ⊆ R
  exactTrace : D ∩ X = T
  best : ∀ E, IsInd G E → E ⊆ R → E ∩ X = T → E.card ≤ D.card

def Valid (G : SimpleGraph V) (R X T : Finset V) : Prop :=
  IsInd G T ∧ T ⊆ R ∧ T ⊆ X

theorem Valid.existsOpt {R X T : Finset V} (ok : Valid G R X T) :
    ∃ D, Opt G R X T D := by
  classical
  let candidates := R.powerset.filter fun E => IsInd G E ∧ E ∩ X = T
  obtain ⟨D,hd,h⟩ := exists_max_image candidates Finset.card
    ⟨T,mem_filter.mpr ⟨mem_powerset.mpr ok.2.1,ok.1,inter_eq_left.mpr ok.2.2⟩⟩
  obtain ⟨hm,i,tr⟩ := mem_filter.mp hd
  exact ⟨D,i,mem_powerset.mp hm,tr,fun E he s t => h E (mem_filter.mpr
    ⟨mem_powerset.mpr s,he,t⟩)⟩

/-- Any deterministic implementation of the optimization subroutine works. -/
structure Oracle (G : SimpleGraph V) where
  run : Finset V → Finset V → Finset V → Finset V
  spec : ∀ ⦃R X T⦄, Valid G R X T → Opt G R X T (run R X T)

noncomputable def defaultOracle (G : SimpleGraph V) : Oracle G := by
  classical
  exact ⟨fun R X T => if h : Valid G R X T then h.existsOpt.choose else ∅, by
    intro R X T h
    simpa only [dif_pos h] using h.existsOpt.choose_spec⟩

theorem Opt.dominates (X : Cut G) {R Z S D C : Finset V} (h : Opt G R Z (S ∩ Z) D)
    (sub : X.wall ⊆ Z) (i : IsInd G S) (s : S ⊆ R) (hc : C ∈ X.parts) :
    (S ∩ C).card ≤ (D ∩ C).card := by
  have trace : ∀ x ∈ Z, x ∈ D ↔ x ∈ S := by
    intro x hx
    have := congrArg (fun W : Finset V => x ∈ W) h.exactTrace
    simpa [hx] using this
  have fw : D ∩ X.wall ⊆ S := fun x hx =>
    (trace x (sub (mem_inter.mp hx).2)).mp (mem_inter.mp hx).1
  have ti := X.splice hc h.ind i fw
  have ds : (D \ C) ∪ (S ∩ C) ⊆ R :=
    union_subset (sdiff_subset.trans h.inDom) (inter_subset_left.trans s)
  have eq : ((D \ C) ∪ (S ∩ C)) ∩ Z = S ∩ Z := by
    ext x
    by_cases hz : x ∈ Z
    · have := trace x hz
      grind
    · simp [hz]
  have a := h.best _ ti ds eq
  have dj : Disjoint (D \ C) (S ∩ C) := by rw [disjoint_left]; grind
  rw [card_union_of_disjoint dj] at a
  have := card_sdiff_add_card_inter D C
  omega

variable [Fintype V]

noncomputable def neighbors (G : SimpleGraph V) (B : Finset V) : Finset V := by
  classical
  exact univ.filter fun x => ∃ y ∈ B, G.Adj x y

omit [DecidableEq V] in
theorem mem_neighbors {B : Finset V} {x : V} :
    x ∈ neighbors G B ↔ ∃ y ∈ B, G.Adj x y := by
  classical
  simp [neighbors]

end MaxMin

