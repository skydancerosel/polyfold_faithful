import SFT.Building.CylPlus

/-!
# Isomorphisms of buildings with additional trivial cylinders

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4.

* **`Building.plusMap`**: an isomorphism `f : v ≅ v'`, a bijection of the additional cylinders which respects the orbits, and rotations of the cylinders give an isomorphism of the buildings with cylinders.
* **`Building.oldOf`**, `Building.exists_cyl_of_iso`: every isomorphism is of this form, if `v` and `v'` have no trivial cylinders; it maps `v` to `v'` and cylinders to cylinders.
* **`Building.eq_refl_of_dir`**: an automorphism which is the identity on `v` and preserves, on every cylinder, one puncture and one direction at it, is the identity.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

local notation "S¹" => AddCircle (1 : ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}
  {k : ℕ} {δ : OrbitsStar H → ℝ}

namespace Building

open CylEnd NodedSurface

variable [T2Space Q] {hk : 3 ≤ k} {hδ : ∀ o, 0 < δ o} {S S' : Type} [Finite S] [Finite S'] {v v' : Building H k δ} {hv : v.data.top = 0} {hv' : v'.data.top = 0} {P : S → orbits H} {P' : S' → orbits H}

/-! ## 1. Isomorphisms from the parts -/

section Dom

variable (hk hδ hv hv' P P') (f : v.dom.Iso v'.dom) (σ : S ≃ S') (g : S → CylEnd.Sp.Iso CylEnd.Sp)

/-- The map on the summands. -/
def plusFun : ∀ i : Option S, (famS v.dom CylEnd.Sp S i).S → (plus P' hk hδ hv').dom.S
  | none => fun y => old P' hk hδ hv' (f.φ y)
  | some s => fun y => cyl P' hk hδ hv' (σ s) ((g s).φ y)

theorem isEmb_plusFun : NodedSurface.IsEmb (Y := (plus P hk hδ hv).dom) (X := (plus P' hk hδ hv').dom) fun x : Σ i, (famS v.dom CylEnd.Sp S i).S => plusFun hk hδ hv' P' f σ g x.1 x.2 := by
  refine NodedSurface.isEmb_dDesc (𝒴 := famS v.dom CylEnd.Sp S) (X := (plus P' hk hδ hv').dom) (κ := plusFun hk hδ hv' P' f σ g) (fun i => ?_) fun i j y y' h => ?_
  · cases i with
    | none => exact (agree_old P' hk hδ hv').emb.comp (isEmb_iso f)
    | some s => exact (agree_cyl P' hk hδ hv' (σ s)).emb.comp (isEmb_iso (g s))
  · cases i with
    | none =>
      cases j with
      | none => rfl
      | some s => exact (old_ne_cyl _ _ _ h).elim
    | some s =>
      cases j with
      | none => exact (old_ne_cyl _ _ _ h.symm).elim
      | some s' => exact congrArg some (σ.injective (cyl_fst h))

theorem not_node_cyl {s : S} {y : CylEnd.Sp.S} {x : (plus P hk hδ hv).dom.S} : s(cyl P hk hδ hv s y, x) ∉ (plus P hk hδ hv).dom.nodes := fun h => by
  obtain ⟨y', rfl⟩ := (agree_cyl P hk hδ hv s).node_mem y x ⟨h, rfl⟩
  have h1 := ((agree_cyl P hk hδ hv s).nodes _ _).1 h
  rw [show (CylEnd.Sp).nodes = ∅ from nodes_spheres] at h1
  exact h1

/-- The isomorphism of the domains. -/
def plusDom : (plus P hk hδ hv).dom.Iso (plus P' hk hδ hv').dom :=
  (isEmb_plusFun hk hδ hv hv' P P' f σ g).iso (fun x => by
    rcases plus_cases x with ⟨y, rfl⟩ | ⟨s, y, rfl⟩
    · obtain ⟨y, rfl⟩ := f.surjective y
      exact ⟨old P hk hδ hv y, rfl⟩
    · obtain ⟨s, rfl⟩ := σ.surjective s
      obtain ⟨y, rfl⟩ := (g s).surjective y
      exact ⟨cyl P hk hδ hv s y, rfl⟩) fun x x' => by
    rcases plus_cases x with ⟨y, rfl⟩ | ⟨s, y, rfl⟩
    · rcases plus_cases x' with ⟨y', rfl⟩ | ⟨s, y', rfl⟩
      · exact ((agree_old P' hk hδ hv').nodes _ _).trans ((f.mem_nodes_iff _ _).trans ((agree_old P hk hδ hv).nodes _ _).symm)
      · refine iff_of_false (fun h => ?_) fun h => ?_
        · rw [Sym2.eq_swap] at h; exact not_node_cyl hk hδ hv' P' h
        · rw [Sym2.eq_swap] at h; exact not_node_cyl hk hδ hv P h
    · exact iff_of_false (not_node_cyl hk hδ hv' P') (not_node_cyl hk hδ hv P)

theorem plusDom_old (y : v.dom.S) : (plusDom hk hδ hv hv' P P' f σ g).φ (old P hk hδ hv y) = old P' hk hδ hv' (f.φ y) := rfl

theorem plusDom_cyl (s : S) (y : CylEnd.Sp.S) : (plusDom hk hδ hv hv' P P' f σ g).φ (cyl P hk hδ hv s y) = cyl P' hk hδ hv' (σ s) ((g s).φ y) := rfl

end Dom

/-- The differential of an isomorphism on `v`. -/
theorem D_of_old {F : (plus P hk hδ hv).dom.Iso (plus P' hk hδ hv').dom} {f : v.dom.Iso v'.dom} (h : ∀ y, F.φ (old P hk hδ hv y) = old P' hk hδ hv' (f.φ y)) (y : v.dom.S) :
    F.D (old P hk hδ hv y) = f.D y := ContinuousLinearMap.ext fun w => by
  have h1 := (isEmb_iso F).tm_comp (agree_old P hk hδ hv).emb y w
  have h2 := (agree_old P' hk hδ hv').emb.tm_comp (isEmb_iso f) y w
  rw [tm_old, funext h] at h1
  rw [tm_old] at h2
  exact h1.symm.trans h2

/-- The differential of an isomorphism on a cylinder. -/
theorem D_of_cyl {F : (plus P hk hδ hv).dom.Iso (plus P' hk hδ hv').dom} {s : S} {s' : S'} {g : CylEnd.Sp.Iso CylEnd.Sp} (h : ∀ y, F.φ (cyl P hk hδ hv s y) = cyl P' hk hδ hv' s' (g.φ y)) (y : CylEnd.Sp.S) :
    F.D (cyl P hk hδ hv s y) = g.D y := ContinuousLinearMap.ext fun w => by
  have h1 := (isEmb_iso F).tm_comp (agree_cyl P hk hδ hv s).emb y w
  have h2 := (agree_cyl P' hk hδ hv' s').emb.tm_comp (isEmb_iso g) y w
  rw [tm_cyl, funext h] at h1
  rw [tm_cyl] at h2
  exact h1.symm.trans h2

theorem image_eq_of_iff' {S S' : Type} {κ : S → S'} (hs : Surjective κ) {A : Set S} {B : Set S'} (h : ∀ x, κ x ∈ B ↔ x ∈ A) : κ '' A = B := by
  ext y
  obtain ⟨x, rfl⟩ := hs y
  exact ⟨fun ⟨x', h1, h2⟩ => h2 ▸ (h x').2 h1, fun h1 => ⟨x, (h x).1 h1, rfl⟩⟩

theorem punct_plus_cyl {s : S} {y : CylEnd.Sp.S} : cyl P hk hδ hv s y ∈ (plus P hk hδ hv).data.punct ↔ y = p0 ∨ y = pI := by
  rw [BuildingData.punct, isFlat_plus.posAll, isFlat_plus.negAll]; exact Iff.rfl

theorem punct_plus_old {y : v.dom.S} : old P hk hδ hv y ∈ (plus P hk hδ hv).data.punct ↔ y ∈ v.data.punct := (agree_old P hk hδ hv).punct y

section Map

variable (f : Iso v v') (σ : S ≃ S') (hP : ∀ s, P' (σ s) = P s) (b : S → ℝ) (hb : ∀ s, (P s).1.k • (b s : S¹) = 0)

/-- The displacement of the cylinders which belongs to the shift of `f`, with a rotation by `b`. -/
def disp (P : S → orbits H) (f : Iso v v') (b : S → ℝ) (s : S) : ℝ × ℝ := (f.comm_a.choose 0 / (P s).1.T, b s)

variable (hk hδ hv hv')

/-- **The isomorphism given by `f`, the bijection `σ` of the cylinders and the rotations by `b_s`.** -/
def plusMap : Iso (plus P hk hδ hv) (plus P' hk hδ hv') where
  φ := plusDom hk hδ hv hv' P P' f.φ σ fun s => shift (disp P f b s)
  neg := image_eq_of_iff' (NodedSurface.Iso.surjective _) fun x => by
    rcases plus_cases x with ⟨y, rfl⟩ | ⟨s, y, rfl⟩
    · exact f.mem_neg y
    · exact ⟨fun h => (shift _).φ.injective ((h : _ = pI).trans (shift_pI _).symm), fun h => (congrArg _ (h : y = pI)).trans (shift_pI _)⟩
  mark := image_eq_of_iff' (NodedSurface.Iso.surjective _) fun x => by
    rcases plus_cases x with ⟨y, rfl⟩ | ⟨s, y, rfl⟩
    · exact f.mem_mark y
    · exact Iff.rfl
  pos := image_eq_of_iff' (NodedSurface.Iso.surjective _) fun x => by
    rcases plus_cases x with ⟨y, rfl⟩ | ⟨s, y, rfl⟩
    · exact f.mem_pos y
    · exact ⟨fun h => (shift _).φ.injective ((h : _ = p0).trans (shift_p0 _).symm), fun h => (congrArg _ (h : y = p0)).trans (shift_p0 _)⟩
  floor _ := rfl
  angle z z' := (image_empty _).symm
  comm_u x hx := by
    rcases plus_cases x with ⟨y, rfl⟩ | ⟨s, y, rfl⟩
    · exact f.comm_u y fun h => hx (punct_plus_old.2 h)
    · obtain ⟨p, rfl⟩ := exists_pt_eq (fun h => hx (punct_plus_cyl.2 (Or.inl h))) fun h => hx (punct_plus_cyl.2 (Or.inr h))
      change cylU (P' (σ s)).1 (par (P' (σ s))) ((shift (disp P f b s)).φ (pt p)) = cylU (P s).1 (par (P s)) (pt p)
      rw [hP]
      exact cylU_shift _ (hb s) p
  comm_a := ⟨f.comm_a.choose, fun x hx => by
    rcases plus_cases x with ⟨y, rfl⟩ | ⟨s, y, rfl⟩
    · have h1 := f.comm_a.choose_spec y fun h => hx (punct_plus_old.2 h)
      rw [(v.isBuilding.isFlat hv).floor] at h1
      exact h1
    · obtain ⟨p, rfl⟩ := exists_pt_eq (fun h => hx (punct_plus_cyl.2 (Or.inl h))) fun h => hx (punct_plus_cyl.2 (Or.inr h))
      change cylA (P' (σ s)).1 ((shift (disp P f b s)).φ (pt p)) = cylA (P s).1 (pt p) + f.comm_a.choose 0
      rw [hP, cylA_shift, disp, mul_div_cancel₀ _ (P s).1.T_pos.ne']⟩

variable {hk hδ hv hv'}

theorem plusMap_old (y : v.dom.S) : (plusMap hk hδ hv hv' f σ hP b hb).φ.φ (old P hk hδ hv y) = old P' hk hδ hv' (f.φ.φ y) := rfl

theorem plusMap_cyl (s : S) (y : CylEnd.Sp.S) : (plusMap hk hδ hv hv' f σ hP b hb).φ.φ (cyl P hk hδ hv s y) = cyl P' hk hδ hv' (σ s) ((shift (disp P f b s)).φ y) := rfl

theorem D_plusMap_old (y : v.dom.S) : (plusMap hk hδ hv hv' f σ hP b hb).φ.D (old P hk hδ hv y) = f.φ.D y := D_of_old (plusMap_old f σ hP b hb) y

theorem D_plusMap_cyl (s : S) (y : CylEnd.Sp.S) : (plusMap hk hδ hv hv' f σ hP b hb).φ.D (cyl P hk hδ hv s y) = (shift (disp P f b s)).D y := D_of_cyl (plusMap_cyl f σ hP b hb s) y

end Map

/-! ## 2. The parts of an isomorphism -/

theorem isTrivialCyl_old (y : v.dom.S) : (plus P hk hδ hv).data.IsTrivialCyl (old P hk hδ hv y) ↔ v.data.IsTrivialCyl y :=
  ((agree_old P hk hδ hv).isTrivialCyl_iff (fun _ _ _ => Or.inl rfl) y).symm

/-- The additional components are trivial cylinders. -/
theorem isTrivialCyl_cyl' (s : S) (y : CylEnd.Sp.S) : (plus P hk hδ hv).data.IsTrivialCyl (cyl P hk hδ hv s y) := by
  obtain ⟨⟨⟩, p, rfl⟩ := sp_surj y
  obtain ⟨x₀, -, -⟩ := v.isBuilding.nontrivial 0 (Nat.zero_le _)
  have h1 := isTrivialCyl_cyl (P s) (par (P s)) (v.data.u x₀) (par_mem _) p
  have h2 := ((agree_cylD (P s) (v.data.u x₀)).isTrivialCyl_iff (fun _ _ _ => Or.inl rfl) (sp () p)).2 h1
  exact ((agree_cyl P hk hδ hv s).isTrivialCyl_iff (fun _ _ _ => Or.inl rfl) _).1 h2

variable (hδ' : ∀ o, δ o < 2 * Real.pi) (nv : ∀ x, ¬ v.data.IsTrivialCyl x) (nv' : ∀ x, ¬ v'.data.IsTrivialCyl x)

include hδ' nv nv' in
theorem image_old (F : Iso (plus P hk hδ hv) (plus P' hk hδ hv')) : (fun y => F.φ.φ (old P hk hδ hv y)) '' univ = range (old P' hk hδ hv') := by
  have h1 : ∀ x : (plus P' hk hδ hv').dom.S, x ∈ range (old P' hk hδ hv') ↔ ¬ (plus P' hk hδ hv').data.IsTrivialCyl x := fun x => by
    rcases plus_cases x with ⟨y, rfl⟩ | ⟨s, y, rfl⟩
    · exact iff_of_true ⟨y, rfl⟩ fun h => nv' y ((isTrivialCyl_old y).1 h)
    · exact iff_of_false (fun ⟨y', h⟩ => old_ne_cyl _ _ _ h) fun h => h (isTrivialCyl_cyl' s y)
  ext x
  rw [h1, image_univ]
  constructor
  · rintro ⟨y, rfl⟩ h
    exact nv y ((isTrivialCyl_old y).1 ((F.isTrivialCyl hk hδ hδ' _).1 h))
  · intro h
    obtain ⟨x, rfl⟩ := F.φ.surjective x
    rcases plus_cases x with ⟨y, rfl⟩ | ⟨s, y, rfl⟩
    · exact ⟨y, rfl⟩
    · exact (h ((F.isTrivialCyl hk hδ hδ' _).2 (isTrivialCyl_cyl' s y))).elim

/-- **The isomorphism `v ≅ v'`** which belongs to an isomorphism of the buildings with cylinders. -/
def oldOf (F : Iso (plus P hk hδ hv) (plus P' hk hδ hv')) : Iso v v' := isoOfAgree (agree_old P hk hδ hv) (agree_old P' hk hδ hv') F (image_old hδ' nv nv' F)

theorem old_oldOf (F : Iso (plus P hk hδ hv) (plus P' hk hδ hv')) (y : v.dom.S) : F.φ.φ (old P hk hδ hv y) = old P' hk hδ hv' ((oldOf hδ' nv nv' F).φ.φ y) :=
  (isoOfAgree_apply _ _ _ _ y).symm

theorem connected_Sp : ConnectedSpace CylEnd.Sp.S := by
  have h := (component_sp (I := Unit) () zeroS)
  have h1 : connectedComponent (p0 : CylEnd.Sp.S) = univ := h.trans (eq_univ_of_forall fun y => by obtain ⟨⟨⟩, p, rfl⟩ := sp_surj y; exact ⟨p, rfl⟩)
  exact connectedSpace_iff_connectedComponent.2 ⟨_, h1⟩

include hδ' nv nv' in
/-- **It maps cylinders to cylinders**, positive punctures to positive ones and negative punctures to negative ones. -/
theorem exists_cyl_of_iso (F : Iso (plus P hk hδ hv) (plus P' hk hδ hv')) (s : S) :
    ∃ (s' : S') (g : CylEnd.Sp.Iso CylEnd.Sp), g.φ p0 = p0 ∧ g.φ pI = pI ∧ ∀ y, F.φ.φ (cyl P hk hδ hv s y) = cyl P' hk hδ hv' s' (g.φ y) := by
  have h1 : ∀ y, ∃ s' y', F.φ.φ (cyl P hk hδ hv s y) = cyl P' hk hδ hv' s' y' := fun y => by
    rcases plus_cases (F.φ.φ (cyl P hk hδ hv s y)) with ⟨y', h⟩ | ⟨s', y', h⟩
    · exact (nv' y' ((isTrivialCyl_old (P := P') (hk := hk) (hδ := hδ) (hv := hv') y').1 (h ▸ (F.isTrivialCyl hk hδ hδ' _).2 (isTrivialCyl_cyl' s y)))).elim
    · exact ⟨s', y', h.symm⟩
  choose τ g hg using h1
  have hc : ∀ y, τ y = τ p0 := by
    have hcl : IsClopen {y | τ y = τ p0} := by
      have h2 : {y | τ y = τ p0} = (fun y => F.φ.φ (cyl P hk hδ hv s y)) ⁻¹' range (cyl P' hk hδ hv' (τ p0)) := by
        ext y
        constructor
        · intro h; exact ⟨g y, ((hg y).trans (by rw [show τ y = τ p0 from h])).symm⟩
        · rintro ⟨y', h⟩; exact (cyl_fst (h.trans (hg y))).symm
      rw [h2]
      exact (agree_cyl P' hk hδ hv' _).emb.isClopen_range.preimage (F.φ.φ.continuous.comp (agree_cyl P hk hδ hv s).emb.continuous)
    have := connected_Sp
    have h3 := hcl.eq_univ ⟨p0, rfl⟩
    exact fun y => (Set.ext_iff.1 h3 y).2 (mem_univ y)
  have hg' : ∀ y, cyl P' hk hδ hv' (τ p0) (g y) = F.φ.φ (cyl P hk hδ hv s y) := fun y => by rw [hg, hc y]
  have he : NodedSurface.IsEmb (X := CylEnd.Sp) (Y := CylEnd.Sp) g := (agree_cyl P' hk hδ hv' (τ p0)).emb.factor ((isEmb_iso F.φ).comp (agree_cyl P hk hδ hv s).emb) hg'
  have hs : Surjective g := by
    have := connected_Sp
    exact range_eq_univ.1 (he.isClopen_range.eq_univ ⟨_, p0, rfl⟩)
  have hn : ∀ x y, s(x, y) ∉ (CylEnd.Sp).nodes := fun x y h => by rw [show (CylEnd.Sp).nodes = ∅ from nodes_spheres] at h; exact h
  refine ⟨τ p0, he.iso hs fun y y' => iff_of_false (hn _ _) (hn _ _), ?_, ?_, fun y => (hg' y).symm⟩
  · have h2 := (F.mem_pos (cyl P hk hδ hv s p0)).2 rfl
    rw [← hg'] at h2; exact h2
  · have h2 := (F.mem_neg (cyl P hk hδ hv s pI)).2 rfl
    rw [← hg'] at h2; exact h2

/-! ## 3. Uniqueness -/

include hδ' in
/-- On a cylinder which is mapped to itself, with its punctures, an automorphism is a rotation. -/
theorem exists_rotation (G : Iso (plus P hk hδ hv) (plus P hk hδ hv)) {s : S} {g : CylEnd.Sp.Iso CylEnd.Sp} (h0 : g.φ p0 = p0) (hI : g.φ pI = pI) (h : ∀ y, G.φ.φ (cyl P hk hδ hv s y) = cyl P hk hδ hv s (g.φ y)) :
    ∃ b : ℝ, (P s).1.k • (b : S¹) = 0 ∧ g = shift (0, b) := by
  have hp : ∀ p, cyl P hk hδ hv s (pt p) ∉ (plus P hk hδ hv).data.punct := fun p h1 => (punct_plus_cyl.1 h1).elim (pt_ne_p0 p) (pt_ne_pI p)
  refine exists_eq_shift (P := (P s).1) (γ := par (P s)) g h0 hI (fun p => ?_) fun p => ?_
  · have h1 := G.comm_a_self hk (fun o => (hδ o).le) hδ' (hp p)
    rw [h] at h1; exact h1
  · have h1 := G.comm_u _ (hp p)
    rw [h] at h1; exact h1

include hδ' nv in
/-- **An automorphism which is the identity on `v` and which preserves on every cylinder a puncture and a direction at it, is the identity.** -/
theorem eq_refl_of_dir (G : Iso (plus P hk hδ hv) (plus P hk hδ hv)) (h : ∀ y, G.φ.φ (old P hk hδ hv y) = old P hk hδ hv y)
    (h' : ∀ s, (G.φ.φ (cyl P hk hδ hv s p0) = cyl P hk hδ hv s p0 ∧ ∃ w : E2, w ≠ 0 ∧ CylEnd.Sp.dir zt p0 (G.φ.D (cyl P hk hδ hv s p0) w) = CylEnd.Sp.dir zt p0 w) ∨
      (G.φ.φ (cyl P hk hδ hv s pI) = cyl P hk hδ hv s pI ∧ ∃ w : E2, w ≠ 0 ∧ CylEnd.Sp.dir et pI (G.φ.D (cyl P hk hδ hv s pI) w) = CylEnd.Sp.dir et pI w)) (x) : G.φ.φ x = x := by
  rcases plus_cases x with ⟨y, rfl⟩ | ⟨s, y, rfl⟩
  · exact h y
  obtain ⟨s', g, g0, gI, hg⟩ := exists_cyl_of_iso hδ' nv nv G s
  obtain rfl : s = s' := by
    rcases h' s with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact cyl_fst (h1.symm.trans (hg _))
    · exact cyl_fst (h1.symm.trans (hg _))
  obtain ⟨b, hb, rfl⟩ := exists_rotation hδ' G g0 gI hg
  have h0 : (b : S¹) = 0 := by
    rcases h' s with ⟨-, w, hw, h1⟩ | ⟨-, w, hw, h1⟩
    · rw [D_of_cyl hg, dir_shift_z _ hw] at h1
      exact left_eq_add.1 h1.symm
    · rw [D_of_cyl hg, dir_shift_e _ hw] at h1
      exact sub_eq_self.1 h1
  rw [hg, shift_eq_refl h0]; rfl

end Building

end SFT
