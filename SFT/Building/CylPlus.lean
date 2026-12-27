import SFT.Building.CylRotation
import SFT.Building.StackCount

/-!
# A building with additional trivial cylinders

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4: the floors of a stable building consist of components which are not trivial cylinders and of trivial cylinders.

* `NodedSurface.dUnion 𝒴`, `BuildingData.dUnion C`: finite disjoint unions of buildings of height one; `BuildingData.agree_dUnion`, **`BuildingData.IsBuilding.dUnion`**.
* `CylEnd.cylD P`: the trivial cylinder over `P`, with a fixed parametrization of the orbit.
* **`Building.plus v P`**: the building `v` of height one together with the trivial cylinders over the orbits `P_s`, `s ∈ S`; `Building.old`, `Building.cyl`: the inclusions of `v` and of the cylinders.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open NodedSurface

/-! ## 1. Disjoint unions -/

section Union

variable {I : Type} [Finite I] (𝒴 𝒴' : I → NodedSurface)

/-- **The disjoint union** of finitely many surfaces. -/
def NodedSurface.dUnion : NodedSurface :=
  disj 𝒴 ∅ finite_empty (fun _ h => absurd h (notMem_empty _)) (fun _ h => absurd h (notMem_empty _)) fun _ h => absurd h (notMem_empty _)

variable {𝒴 𝒴'}

/-- The inclusion of a summand. -/
def NodedSurface.dInj (i : I) (y : (𝒴 i).S) : (dUnion 𝒴).S := (⟨i, y⟩ : Σ i, (𝒴 i).S)

theorem NodedSurface.isEmb_dInj (i : I) : IsEmb (Y := 𝒴 i) (X := dUnion 𝒴) (dInj i) := isEmb_inj i

theorem NodedSurface.dInj_inj {i : I} {y y' : (𝒴 i).S} (h : (dInj i y : (dUnion 𝒴).S) = dInj i y') : y = y' := (isEmb_dInj i).injective h

theorem NodedSurface.dInj_fst {i j : I} {y : (𝒴 i).S} {y' : (𝒴 j).S} (h : (dInj i y : (dUnion 𝒴).S) = dInj j y') : i = j := congrArg Sigma.fst h

theorem NodedSurface.dInj_surj (x : (dUnion 𝒴).S) : ∃ i y, dInj i y = x := ⟨x.1, x.2, rfl⟩

theorem NodedSurface.tm_dInj (i : I) (y : (𝒴 i).S) : tm (𝒴 i) (dUnion 𝒴) (dInj i) y = ContinuousLinearMap.id ℝ E2 := tm_inj i y

theorem NodedSurface.mem_nodes_dUnion {x x' : (dUnion 𝒴).S} : s(x, x') ∈ (dUnion 𝒴).nodes ↔ ∃ i y y', s(y, y') ∈ (𝒴 i).nodes ∧ x = dInj i y ∧ x' = dInj i y' := by
  constructor
  · rintro (⟨i, q, hq, h⟩ | h)
    · induction q using Sym2.ind with
      | _ y y' =>
        rcases Sym2.eq_iff.1 (h.trans (Sym2.map_mk _ y y')) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨i, y, y', hq, h1, h2⟩
        · exact ⟨i, y', y, Sym2.eq_swap ▸ hq, h1, h2⟩
    · exact absurd h (notMem_empty _)
  · rintro ⟨i, y, y', h, rfl, rfl⟩
    exact Or.inl ⟨i, _, h, rfl⟩

/-- Embeddings of the summands with disjoint images give an embedding of the disjoint union. -/
theorem NodedSurface.isEmb_dDesc {X : NodedSurface} {κ : ∀ i, (𝒴 i).S → X.S} (h : ∀ i, IsEmb (Y := 𝒴 i) (X := X) (κ i)) (hκ : ∀ i j y y', κ i y = κ j y' → i = j) :
    IsEmb (Y := dUnion 𝒴) (X := X) (fun x : Σ i, (𝒴 i).S => κ x.1 x.2) := isEmb_desc h hκ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}
  {k : ℕ} {δ : OrbitsStar H → ℝ}

namespace BuildingData

/-- Data on one floor. -/
structure IsFlat {X : NodedSurface} (B : BuildingData H X) : Prop where
  top : B.top = 0
  floor : ∀ x, B.floor x = 0
  angle : ∀ x y, B.angle x y = ∅

theorem IsFlat.not_isIface {X : NodedSurface} {B : BuildingData H X} (h : B.IsFlat) (x y : X.S) : ¬ B.IsIface x y := fun h1 => by
  have := h1.2; rw [h.floor, h.floor] at this; omega

theorem IsFlat.posAll {X : NodedSurface} {B : BuildingData H X} (h : B.IsFlat) : B.posAll = B.pos :=
  union_eq_left.2 fun _ ⟨_, h1⟩ => (h.not_isIface _ _ h1).elim

theorem IsFlat.negAll {X : NodedSurface} {B : BuildingData H X} (h : B.IsFlat) : B.negAll = B.neg :=
  union_eq_left.2 fun _ ⟨_, h1⟩ => (h.not_isIface _ _ h1).elim

theorem IsBuilding.isFlat {X : NodedSurface} {B : BuildingData H X} (hB : B.IsBuilding k δ) (h : B.top = 0) : B.IsFlat where
  top := h
  floor x := Nat.le_zero.1 (h ▸ hB.floor_le x)
  angle x y := hB.angle_empty x y fun h1 => by
    have h2 := h1.2; have h3 := hB.floor_le y; omega

/-- **The disjoint union** of data on one floor. -/
def dUnion (C : ∀ i, BuildingData H (𝒴 i)) : BuildingData H (NodedSurface.dUnion 𝒴) where
  neg := {x | x.2 ∈ (C x.1).neg}
  mark := {x | x.2 ∈ (C x.1).mark}
  pos := {x | x.2 ∈ (C x.1).pos}
  top := 0
  floor _ := 0
  orbit x := (C x.1).orbit x.2
  a x := (C x.1).a x.2
  u x := (C x.1).u x.2
  angle _ _ := ∅

variable {C : ∀ i, BuildingData H (𝒴 i)} {C' : ∀ i, BuildingData H (𝒴' i)}

theorem isFlat_dUnion : (dUnion C).IsFlat := ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- Embeddings of data on one floor. -/
theorem IsFlat.agree {X Y : NodedSurface} {ι : Y.S → X.S} {C : BuildingData H Y} {B : BuildingData H X} (hC : C.IsFlat) (hB : B.IsFlat) (h : NodedSurface.IsEmb (X := X) (Y := Y) ι)
    (hn : ∀ y y', s(ι y, ι y') ∈ X.nodes ↔ s(y, y') ∈ Y.nodes) (hn' : ∀ y x, s(ι y, x) ∈ X.nodes → x ∈ range ι) (h1 : ∀ y, ι y ∈ B.neg ↔ y ∈ C.neg) (h2 : ∀ y, ι y ∈ B.mark ↔ y ∈ C.mark)
    (h3 : ∀ y, ι y ∈ B.pos ↔ y ∈ C.pos) (h4 : ∀ y, C.orbit y = B.orbit (ι y)) (h5 : ∀ y, C.a y = B.a (ι y)) (h6 : ∀ y, C.u y = B.u (ι y)) : Agree ι C B 0 where
  emb := h
  floor y := by rw [hC.floor, hB.floor]
  nodes := hn
  node_mem y x hx := hn' y x hx.1
  mark := h2
  pos y := by rw [hC.posAll, hB.posAll]; exact h3 y
  neg y := by rw [hC.negAll, hB.negAll]; exact h1 y
  orbit := h4
  a := h5
  u := h6
  angle y y' := by rw [hC.angle, hB.angle, preimage_empty]

/-- The summands are parts of the union. -/
theorem agree_dUnion (h : ∀ i, (C i).IsFlat) (i : I) : Agree (dInj i) (C i) (dUnion C) 0 :=
  (h i).agree isFlat_dUnion (isEmb_dInj i) (fun y y' => by
    rw [mem_nodes_dUnion]
    refine ⟨fun ⟨j, z, z', h1, h2, h3⟩ => ?_, fun h1 => ⟨i, y, y', h1, rfl, rfl⟩⟩
    obtain rfl := dInj_fst h2
    rw [dInj_inj h2, dInj_inj h3]; exact h1) (fun y x h1 => by
    obtain ⟨j, z, z', -, h2, rfl⟩ := mem_nodes_dUnion.1 h1
    obtain rfl := dInj_fst h2
    exact ⟨z', rfl⟩) (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ => rfl) (fun _ => rfl) fun _ => rfl

theorem free_dUnion (hf : ∀ i, Disjoint ((C i).neg ∪ (C i).mark ∪ (C i).pos) (𝒴 i).nodalPts) : Disjoint ((dUnion C).neg ∪ (dUnion C).mark ∪ (dUnion C).pos) (NodedSurface.dUnion 𝒴).nodalPts := by
  rw [disjoint_left]
  rintro ⟨i, y⟩ h1 ⟨q, hq, h2⟩
  refine disjoint_left.1 (hf i) h1 ?_
  obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 h2
  obtain ⟨j, w, w', h3, h4, -⟩ := mem_nodes_dUnion.1 hq
  obtain rfl := dInj_fst (𝒴 := 𝒴) (y := y) h4
  rw [dInj_inj (𝒴 := 𝒴) (y := y) h4]
  exact ⟨_, h3, Sym2.mem_mk_left _ _⟩

/-- **Unions of stable buildings of height one are stable buildings.** -/
theorem IsBuilding.dUnion [T2Space Q] [Nonempty I] (hC : ∀ i, (C i).IsBuilding k δ) (h : ∀ i, (C i).IsFlat) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) : (BuildingData.dUnion C).IsBuilding k δ := by
  refine IsBuilding.of_cover (agree_dUnion h) hC dInj_surj hk hδ (free_dUnion fun i => (hC i).free_nodal) (fun _ => le_rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => Or.inl rfl) (fun _ _ _ => rfl)
    (fun z z' h1 => (isFlat_dUnion.not_isIface _ _ h1).elim) fun i hi => ?_
  obtain ⟨y, -, hy⟩ := (hC (Classical.arbitrary I)).nontrivial 0 (Nat.zero_le _)
  exact ⟨dInj _ y, (Nat.le_zero.1 hi).symm, fun h1 => hy (((agree_dUnion h _).isTrivialCyl_iff (fun _ _ _ => Or.inl rfl) y).2 h1)⟩

/-- Embeddings of the summands give an embedding of the unions. -/
theorem agree_dUnion_map (h : ∀ i, (C i).IsFlat) (h' : ∀ i, (C' i).IsFlat) {ε : ∀ i, (𝒴 i).S → (𝒴' i).S} (hε : ∀ i, Agree (ε i) (C i) (C' i) 0) :
    Agree (fun x : (NodedSurface.dUnion 𝒴).S => (dInj x.1 (ε x.1 x.2) : (NodedSurface.dUnion 𝒴').S)) (dUnion C) (dUnion C') 0 := by
  have hemb : NodedSurface.IsEmb (X := NodedSurface.dUnion 𝒴') (Y := NodedSurface.dUnion 𝒴) fun x => dInj x.1 (ε x.1 x.2) :=
    isEmb_desc (𝒴 := 𝒴) (X := NodedSurface.dUnion 𝒴') (κ := fun i y => dInj i (ε i y)) (fun i => (isEmb_dInj i).comp (hε i).emb) fun i j y y' h1 => dInj_fst h1
  refine isFlat_dUnion.agree isFlat_dUnion hemb ?_ ?_ (fun x => ?_) (fun x => (hε x.1).mark x.2) (fun x => ?_) (fun x => (hε x.1).orbit x.2) (fun x => (hε x.1).a x.2) fun x => (hε x.1).u x.2
  · rintro ⟨i, y⟩ ⟨j, y'⟩
    refine mem_nodes_dUnion.trans (Iff.trans ?_ mem_nodes_dUnion.symm)
    constructor
    · rintro ⟨l, z, z', h1, h2, h3⟩
      obtain rfl := dInj_fst h2
      obtain rfl := dInj_fst h3
      rw [← dInj_inj h2, ← dInj_inj h3] at h1
      exact ⟨_, y, y', ((hε _).nodes _ _).1 h1, rfl, rfl⟩
    · rintro ⟨l, z, z', h1, h2, h3⟩
      obtain rfl := dInj_fst (𝒴 := 𝒴) (y := y) h2
      obtain rfl := dInj_fst (𝒴 := 𝒴) (y := y') h3
      obtain rfl := dInj_inj (𝒴 := 𝒴) (y := y) h2
      obtain rfl := dInj_inj (𝒴 := 𝒴) (y := y') h3
      exact ⟨_, _, _, ((hε _).nodes _ _).2 h1, rfl, rfl⟩
  · rintro ⟨i, y⟩ x h1
    obtain ⟨j, z, z', h2, h3, rfl⟩ := mem_nodes_dUnion.1 h1
    obtain rfl := dInj_fst h3
    rw [← dInj_inj h3] at h2
    obtain ⟨w, rfl⟩ := (hε i).node_mem y z' ⟨h2, by rw [(h' i).floor, (h' i).floor]⟩
    exact ⟨dInj i w, rfl⟩
  · have := (hε x.1).neg x.2
    rwa [(h _).negAll, (h' _).negAll] at this
  · have := (hε x.1).pos x.2
    rwa [(h _).posAll, (h' _).posAll] at this

end BuildingData

end Union

/-! ## 2. The trivial cylinder over an orbit -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}
  {k : ℕ} {δ : OrbitsStar H → ℝ}

namespace CylEnd

/-- A parametrization of the orbit. -/
def par (P : orbits H) : EmbeddedLoop E Q := P.1.reps_nonempty.some

theorem par_mem (P : orbits H) : par P ∈ P.1.reps := P.1.reps_nonempty.some_mem

open Classical in
/-- **The trivial cylinder over `P`** as data on one floor, with the positive puncture `0` and the negative puncture `∞`. -/
def cylD (P : orbits H) : BuildingData H Sp where
  neg := {pI}
  mark := ∅
  pos := {p0}
  top := 0
  floor _ := 0
  orbit x := if x = p0 ∨ x = pI then some P else none
  a := cylA P.1
  u := cylU P.1 (par P)
  angle _ _ := ∅

theorem isFlat_cylD (P : orbits H) : (cylD P).IsFlat := ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem isFlat_cylData (P : orbits H) (γ : EmbeddedLoop E Q) (q₀ : Q) : (cylData P γ q₀).IsFlat := ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- The sphere with two punctures as a component of a larger union of spheres. -/
theorem isEmb_sp {I : Type} [Finite I] (i : I) : IsEmb (Y := Sp) (X := spheres I) fun y => sp i y.2 := by
  have hs : ∀ (J K : Type) (_ : Finite J) (_ : Finite K) (c : K), ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ fun y : (spheres J).S => (sp c y.2 : (spheres K).S) := fun J K _ _ c y => by
    obtain ⟨j, p, rfl⟩ := sp_surj y
    exact contMDiffAt_sp_iff.2 ((contMDiff_sigmaMk (M := fun _ : K => S2) c) p)
  refine ⟨?_, hs _ _ _ _ i, fun y => ⟨fun x => sp () x.2, fun z => ?_, hs _ _ _ _ () _⟩, fun y v => ?_⟩
  · refine IsOpenEmbedding.of_continuous_injective_isOpenMap (hs _ _ _ _ i).continuous (fun y y' h => ?_) fun U hU => ?_
    · obtain ⟨⟨⟩, p, rfl⟩ := sp_surj y
      obtain ⟨⟨⟩, p', rfl⟩ := sp_surj y'
      exact congrArg (sp ()) (sp_inj.1 h).2
    · have h1 : (fun y : (Sp).S => (sp i y.2 : (spheres I).S)) '' U = sp i '' (sp () ⁻¹' U) := by
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩
          obtain ⟨⟨⟩, p, rfl⟩ := sp_surj y
          exact ⟨p, hy, rfl⟩
        · rintro ⟨p, hp, rfl⟩
          exact ⟨sp () p, hp, rfl⟩
      rw [h1]
      exact (isOpenEmbedding_sp i).isOpenMap _ (hU.preimage (isOpenEmbedding_sp ()).continuous)
  · obtain ⟨⟨⟩, p, rfl⟩ := sp_surj z; rfl
  · obtain ⟨⟨⟩, p, rfl⟩ := sp_surj y
    have h1 : tm Sp (spheres I) (fun y => sp i y.2) (sp () p) = ContinuousLinearMap.id ℝ E2 := by
      refine (mfderiv_sp (g := fun p => (sp i p : (spheres I).S)) (fun _ => rfl) p).trans ?_
      exact mfderiv_sigmaMk (M := fun _ : I => S2) (J₀ := 𝓘(ℝ, E2)) i p
    rw [h1]; rfl

theorem agree_cylD (P : orbits H) (q₀ : Q) : BuildingData.Agree (fun y : Sp.S => (sp false y.2 : (spheres Bool).S)) (cylD P) (cylData P (par P) q₀) 0 := by
  have hn : ∀ (I : Type) (_ : Finite I) (x y : (spheres I).S), s(x, y) ∉ (spheres I).nodes := fun I _ x y h => by rw [nodes_spheres] at h; exact h
  have hsp : ∀ (y : Sp.S) (q : S2), (sp false y.2 : (spheres Bool).S) = sp false q ↔ y = sp () q := fun y q => by
    obtain ⟨⟨⟩, p, rfl⟩ := sp_surj y
    exact ⟨fun h => congrArg (sp ()) (sp_inj.1 h).2, fun h => congrArg (sp false) (sp_inj.1 h).2⟩
  refine (isFlat_cylD P).agree (isFlat_cylData P (par P) q₀) (isEmb_sp false) (fun y y' => iff_of_false (hn _ _ _ _) (hn _ _ _ _)) (fun y x h => absurd h (hn _ _ _ _)) (fun y => hsp y _) (fun y => ?_)
    (fun y => hsp y _) (fun y => ?_) (fun y => rfl) fun y => rfl
  · refine iff_of_false (fun ⟨p, _, h⟩ => ?_) (notMem_empty _)
    exact absurd (sp_inj.1 h).1 (by simp)
  · have h1 : (sp false y.2 = sp false zeroS ∨ (sp false y.2 : (spheres Bool).S) = sp false inftyS) ↔ (y = p0 ∨ y = pI) := or_congr (hsp y _) (hsp y _)
    by_cases h2 : y = p0 ∨ y = pI
    · exact (if_pos h2).trans (if_pos (h1.2 h2)).symm
    · exact (if_neg h2).trans (if_neg fun h3 => h2 (h1.1 h3)).symm

end CylEnd

namespace Building

open CylEnd

/-! ## 3. Additional cylinders -/

section Plus

variable {S : Type}

/-- The surface `X` and the surfaces `Z`, one for each `s ∈ S`. -/
def famS (X Z : NodedSurface) (S : Type) : Option S → NodedSurface
  | none => X
  | some _ => Z

/-- The data on them. -/
def famD {X Z : NodedSurface} (B : BuildingData H X) (C : S → BuildingData H Z) : ∀ i, BuildingData H (famS X Z S i)
  | none => B
  | some s => C s

variable [Finite S] {v : Building H k δ} (P : S → orbits H)

theorem isFlat_famD {X Z : NodedSurface} {B : BuildingData H X} {C : S → BuildingData H Z} (h : B.IsFlat) (h' : ∀ s, (C s).IsFlat) : ∀ i, (famD B C i).IsFlat
  | none => h
  | some s => h' s

variable (v) in
/-- The data of `v` and of the cylinders over `P_s`. -/
def plusData : BuildingData H (NodedSurface.dUnion (famS v.dom CylEnd.Sp S)) := BuildingData.dUnion (famD v.data fun s => cylD (P s))

theorem isBuilding_plusData [T2Space Q] (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (hv : v.data.top = 0) : (plusData v P).IsBuilding k δ := by
  obtain ⟨x₀, -, hx₀⟩ := v.isBuilding.nontrivial 0 (Nat.zero_le _)
  let q₀ : Q := v.data.u x₀
  have hf := v.isBuilding.isFlat hv
  have f1 := isFlat_famD (S := S) (C := fun s => cylD (P s)) hf fun s => isFlat_cylD (P s)
  have f2 := isFlat_famD (S := S) (C := fun s => cylData (P s) (par (P s)) q₀) hf fun s => isFlat_cylData _ _ _
  have h1 : (BuildingData.dUnion (famD (S := S) v.data fun s => cylData (P s) (par (P s)) q₀)).IsBuilding k δ :=
    BuildingData.IsBuilding.dUnion (fun i => match i with
      | none => v.isBuilding
      | some s => isBuilding_cylData _ _ _ (par_mem _) hk δ) f2 hk hδ
  let ε : ∀ i : Option S, (famS v.dom CylEnd.Sp S i).S → (famS v.dom (spheres Bool) S i).S := fun i => match i with
    | none => id
    | some s => fun y : (CylEnd.Sp).S => (sp false y.2 : (spheres Bool).S)
  have hε : ∀ i, BuildingData.Agree (ε i) (famD v.data (fun s => cylD (P s)) i) (famD v.data (fun s => cylData (P s) (par (P s)) q₀) i) 0 := fun i => match i with
    | none => BuildingData.Agree.refl _
    | some s => agree_cylD _ _
  have hfree : Disjoint ((plusData v P).neg ∪ (plusData v P).mark ∪ (plusData v P).pos) (NodedSurface.dUnion (famS v.dom CylEnd.Sp S)).nodalPts := BuildingData.free_dUnion fun i => match i with
    | none => v.isBuilding.free_nodal
    | some s => by
      have : (famS v.dom CylEnd.Sp S (some s)).nodalPts = ∅ := nodalPts_spheres
      rw [this]; exact disjoint_empty _
  have hA := BuildingData.agree_dUnion_map f1 f2 hε
  refine hA.isBuilding h1 hk hδ (hfree.mono_left ?_) (fun _ => le_rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) fun i hi => ?_
  · exact union_subset_union_left _ subset_union_left
  · refine ⟨NodedSurface.dInj none x₀, (Nat.le_zero.1 hi).symm, fun h2 => hx₀ ?_⟩
    exact ((BuildingData.agree_dUnion f2 none).isTrivialCyl_iff (fun _ _ _ => Or.inl rfl) x₀).2 h2

variable [T2Space Q] (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (hv : v.data.top = 0)

/-- **The building `v` of height one together with the trivial cylinders over `P_s`, `s ∈ S`.** -/
def plus : Building H k δ := ⟨_, plusData v P, isBuilding_plusData P hk hδ hv⟩

/-- The inclusion of `v`. -/
def old (y : v.dom.S) : (plus P hk hδ hv).dom.S := NodedSurface.dInj (𝒴 := famS v.dom CylEnd.Sp S) none y

/-- The inclusion of the cylinder `s`. -/
def cyl (s : S) (y : CylEnd.Sp.S) : (plus P hk hδ hv).dom.S := NodedSurface.dInj (𝒴 := famS v.dom CylEnd.Sp S) (some s) y

theorem agree_old : BuildingData.Agree (old P hk hδ hv) v.data (plus P hk hδ hv).data 0 :=
  BuildingData.agree_dUnion (isFlat_famD (C := fun s => cylD (P s)) (v.isBuilding.isFlat hv) fun s => isFlat_cylD (P s)) none

theorem agree_cyl (s : S) : BuildingData.Agree (cyl P hk hδ hv s) (cylD (P s)) (plus P hk hδ hv).data 0 :=
  BuildingData.agree_dUnion (isFlat_famD (C := fun s => cylD (P s)) (v.isBuilding.isFlat hv) fun s => isFlat_cylD (P s)) (some s)

variable {P hk hδ hv}

theorem plus_cases (x : (plus P hk hδ hv).dom.S) : (∃ y, old P hk hδ hv y = x) ∨ ∃ s y, cyl P hk hδ hv s y = x := by
  obtain ⟨i, y, rfl⟩ := NodedSurface.dInj_surj (𝒴 := famS v.dom CylEnd.Sp S) x
  cases i with
  | none => exact Or.inl ⟨y, rfl⟩
  | some s => exact Or.inr ⟨s, y, rfl⟩

theorem old_ne_cyl (y : v.dom.S) (s : S) (y' : CylEnd.Sp.S) : old P hk hδ hv y ≠ cyl P hk hδ hv s y' := fun h => by
  have := NodedSurface.dInj_fst (𝒴 := famS v.dom CylEnd.Sp S) h
  exact absurd this (by simp)

theorem cyl_fst {s s' : S} {y y' : CylEnd.Sp.S} (h : cyl P hk hδ hv s y = cyl P hk hδ hv s' y') : s = s' := Option.some_injective _ (NodedSurface.dInj_fst (𝒴 := famS v.dom CylEnd.Sp S) h)

theorem cyl_inj {s : S} {y y' : CylEnd.Sp.S} (h : cyl P hk hδ hv s y = cyl P hk hδ hv s y') : y = y' := (agree_cyl P hk hδ hv s).emb.injective h

theorem old_inj {y y' : v.dom.S} (h : old P hk hδ hv y = old P hk hδ hv y') : y = y' := (agree_old P hk hδ hv).emb.injective h

theorem isFlat_plus : (plus P hk hδ hv).data.IsFlat := BuildingData.isFlat_dUnion

theorem top_plus : (plus P hk hδ hv).data.top = 0 := rfl

theorem tm_old (y : v.dom.S) : tm v.dom (plus P hk hδ hv).dom (old P hk hδ hv) y = ContinuousLinearMap.id ℝ E2 := NodedSurface.tm_dInj (𝒴 := famS v.dom CylEnd.Sp S) none y

theorem tm_cyl (s : S) (y : CylEnd.Sp.S) : tm CylEnd.Sp (plus P hk hδ hv).dom (cyl P hk hδ hv s) y = ContinuousLinearMap.id ℝ E2 := NodedSurface.tm_dInj (𝒴 := famS v.dom CylEnd.Sp S) (some s) y

theorem mem_pos_old (y : v.dom.S) : old P hk hδ hv y ∈ (plus P hk hδ hv).data.pos ↔ y ∈ v.data.pos := Iff.rfl

theorem mem_neg_old (y : v.dom.S) : old P hk hδ hv y ∈ (plus P hk hδ hv).data.neg ↔ y ∈ v.data.neg := Iff.rfl

theorem mem_pos_cyl (s : S) (y : CylEnd.Sp.S) : cyl P hk hδ hv s y ∈ (plus P hk hδ hv).data.pos ↔ y = p0 := Iff.rfl

theorem mem_neg_cyl (s : S) (y : CylEnd.Sp.S) : cyl P hk hδ hv s y ∈ (plus P hk hδ hv).data.neg ↔ y = pI := Iff.rfl

theorem orbit_old (y : v.dom.S) : (plus P hk hδ hv).data.orbit (old P hk hδ hv y) = v.data.orbit y := rfl

theorem orbit_p0 (s : S) : (plus P hk hδ hv).data.orbit (cyl P hk hδ hv s p0) = some (P s) := if_pos (Or.inl rfl)

theorem orbit_pI (s : S) : (plus P hk hδ hv).data.orbit (cyl P hk hδ hv s pI) = some (P s) := if_pos (Or.inr rfl)

end Plus

end Building

end SFT
