import SFT.Building.CanonicalIso
import SFT.Building.ChartData
import SFT.Building.NearIdentityPoints
import SFT.Building.LimitFamily

/-!
# Fullness: isomorphisms between the glued buildings near the centre come from automorphisms of the centre

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 10 (Proposition 10.1); HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Chapter 3;
blueprint for the stable buildings, Section 11.

Let `X` be data for a chart at a building over a closed manifold, with the parameter set `O` (the slice `ℓ = ℓ(v₀)` of the local model) and the group `G` of automorphisms of the building.

* `ChartData.angle_eq_of_iso`, **`ChartData.eq_of_iso`**: if `Φ : Ψ(p) → Ψ(p')` is the identity of `S`, `p, p' ∈ O`, and the domains have the same parameter, then `p' = p`.
* **`ChartData.exists_limit_aut`**: for `p_n, p'_n → p₀` in `O` isomorphisms `Φ_n : Ψ(p_n) → Ψ(p'_n)` converge to an automorphism `f ∈ G`, also in the necks.
* **`ChartData.exists_full_nhds`** (11.1): there is a neighbourhood `W` of `p₀` such that every isomorphism `Φ : Ψ(p) → Ψ(p')`, `p, p' ∈ O ∩ W`, is `[y] ↦ [f(y)]` for an `f ∈ G` with
  `p' = f ∗ p`.
* **`ChartData.exists_isFull`**, **`Building.exists_full_chartData`** (11.2): smaller data are full; so every building over a closed manifold has data for a chart which are full, and also
  with a parameter set in a given neighbourhood of the centre. `ChartData.IsFull.existsUnique`: the automorphism `f` is unique.
  `exists_full_chartData_ellipsoid`: an example of height two over the ellipsoid.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-! ## 1. Points off the discs as limits -/

/-- A sequence which converges to a point off the discs is a lift of its images in the glued surfaces. -/
theorem isLift_of_notMem_union {X : NodalSurface 0} {𝒟 : SmallDiskStructure X} {ι : Type} {𝒰 : Ultrafilter ι} {a : PlumbingPar X} {aa : ι → PlumbingPar X} {y : X.S} (hy : y ∉ 𝒟.union) {q : ι → X.S}
    (hq : Tendsto q 𝒰 (𝓝 y)) : IsLift 𝒰 𝒟 a aa (fun n => 𝒟.proj (aa n) (q n)) (𝒟.proj a y) y q := by
  have h1 : ∀ {z : X.S} (b : PlumbingPar X), z ∉ 𝒟.union → z ∈ 𝒟.dom b := fun b hz => mem_dom_of_not_mem fun x hx => hz (mem_union.2 ⟨x, disk_subset_cdisk _ _ hx⟩)
  refine ⟨h1 a hy, rfl, hq, ?_, Eventually.of_forall fun _ => rfl, fun x hx => absurd (mem_union.2 ⟨x, hx ▸ self_mem_cdisk x zero_le_one⟩) hy⟩
  filter_upwards [hq.eventually ((isClosed_union (𝒟 := 𝒟)).isOpen_compl.mem_nhds hy)] with n hn using h1 _ hn

namespace ChartData

variable {X : ChartData δ}

/-! ## 2. Isomorphisms which are the identity of `S` -/

theorem glueReg {p : X.Sp 0} (hp : p ∈ X.O) : GlueReg p.1 := GlueReg.of_mem (mem_glueDom hp)

theorem mem_range {p : X.Sp 0} (hp : p ∈ X.O) : ∀ ζ ∉ (glueBuilding X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO p) p.1).punct, (glueMap X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO p) p.1 ζ).2 ∈ range X.L.emb :=
  glueMap_mem_of_tgt_eq (hβ := X.hβ) (R := X.R) _ (tgtDom_of_mem hp) (mem_O_iff.1 hp).1.2.2.2.1

theorem mem_dom_of_core {c : X.I} {y : (X.Y c).S} (hy : y ∉ (X.𝓕.S.G c).𝒟.union) (p : X.Sp 0) : (⟨c, y⟩ : (NodedSurface.sigma X.Y).S) ∈ MultiDisks.core X.𝓕.𝔅.𝒟 (gluePar p.1) := fun x _ hx => by
  rw [X.𝓕.discs] at hx
  exact hy (mem_union.2 ⟨x, hx⟩)

/-- **The angles are determined**: if `Φ : Ψ(p) → Ψ(p')` is the identity of `S`, then `p` and `p'` have the same angles at the interface pairs which are not glued. -/
theorem angle_eq_of_iso {p p' : X.Sp 0} (hp : p ∈ X.O) (hp' : p' ∈ X.O) (Φ : Building.Iso (glued p hp) (glued p' hp')) (hd : ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1), y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p'.1))
    (hΦ : ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1), Φ.φ.φ (pr p y) = pr p' y) (z : IfacePair X.B) (h0 : (gluePar p.1).at' z.1.1 = 0) (h0' : (gluePar p'.1).at' z.1.1 = 0) :
    angleOf δ X.𝓕.𝔅 X.hB p'.1.2.2 z.1.1 z.1.2 = angleOf δ X.𝓕.𝔅 X.hB p.1.2.2 z.1.1 z.1.2 := by
  have key : ∀ (q : X.Sp 0), (gluePar q.1).at' z.1.1 = 0 → (glueBuilding X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO q) q.1).angle (pr q z.1.1) (pr q z.1.2) =
      Prod.map (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar q.1) (X.𝓕.agrees_parO q) z.1.1) (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar q.1) (X.𝓕.agrees_parO q) z.1.2) '' angleOf δ X.𝓕.𝔅 X.hB q.1.2.2 z.1.1 z.1.2 := fun q hq => by
    obtain ⟨m, m'⟩ := BuildingData.mem_core_of_nodes (𝒟 := X.𝓕.𝔅.𝒟) z.2.1 hq
    ext w
    constructor
    · rintro ⟨x, x', h1, h2, h3, h4, hw⟩
      obtain ⟨l, l'⟩ := BuildingData.mem_core_of_nodes (𝒟 := X.𝓕.𝔅.𝒟) h1.1 h2
      obtain rfl := MultiDisks.injOn_core _ l m h3
      obtain rfl := MultiDisks.injOn_core _ l' m' h4
      exact hw
    · exact fun hw => ⟨_, _, z.2, hq, rfl, rfl, hw⟩
  obtain ⟨m, m'⟩ := BuildingData.mem_core_of_nodes (𝒟 := X.𝓕.𝔅.𝒟) z.2.1 h0
  have m := MultiDisks.core_subset_dom m
  have m' := MultiDisks.core_subset_dom m'
  have hD : ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1), ∀ v : E2, (show E2 →L[ℝ] E2 from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Φ.φ.φ (pr p y)) (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p) y v) =
      MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar p'.1) (X.𝓕.agrees_parO p') y v := fun y hy v => by
    have h1 := MultiDisks.mfderiv_comp_proj (X.𝓕.agrees_parO p) (f := Φ.φ.φ) hy (Φ.φ.φ.contMDiff.mdifferentiableAt (by simp)) v
    refine h1.symm.trans ?_
    have h2 : (Φ.φ.φ ∘ MultiDisks.proj X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p)) =ᶠ[𝓝 y] MultiDisks.proj X.𝓕.𝔅.𝒟 (gluePar p'.1) (X.𝓕.agrees_parO p') :=
      Filter.mem_of_superset (MultiDisks.isOpen_dom.mem_nhds hy) fun q hq => hΦ q hq
    exact congrArg (fun T : E2 →L[ℝ] E2 => T v) h2.mfderiv_eq
  have h1 := Φ.angle (pr p z.1.1) (pr p z.1.2)
  rw [hΦ _ m, hΦ _ m'] at h1
  have h2 := (key p' h0').symm.trans (h1.trans (congrArg _ (key p h0)))
  have h3 : Injective (Prod.map (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar p'.1) (X.𝓕.agrees_parO p') z.1.1) (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar p'.1) (X.𝓕.agrees_parO p') z.1.2)) :=
    (MultiDisks.D_bijective _ (hd _ m)).1.prodMap (MultiDisks.D_bijective _ (hd _ m')).1
  refine h3.image_injective (h2.trans ((image_image _ _ _).trans (image_congr fun w _ => ?_)))
  exact Prod.ext (hD _ m w.1) (hD _ m' w.2)

/-- **Rigidity**: let `Φ : Ψ(p) → Ψ(p')`, `p, p' ∈ O`, be the identity of `S`, where the two surfaces have the same parameter. Then `p' = p`. -/
theorem eq_of_iso {p p' : X.Sp 0} (hp : p ∈ X.O) (hp' : p' ∈ X.O) (Φ : Building.Iso (glued p hp) (glued p' hp')) (ho : X.𝓕.parO p' = X.𝓕.parO p)
    (hΦ : ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1), Φ.φ.φ (pr p y) = pr p' y) : p' = p := by
  have g := glueReg hp
  have g' := glueReg hp'
  have o := (goodAt hp).param
  have o' := (goodAt hp').param
  have hpar : gluePar p'.1 = gluePar p.1 := by rw [BuildingFamily.gluePar_eq g' o', BuildingFamily.gluePar_eq g o, ho]
  have hd : ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1), y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p'.1) := fun y hy => by rw [hpar]; exact hy
  have hfam : X.𝓕.famPar p' = X.𝓕.famPar p := funext fun c => by rw [← optO_val _ (o' c), ← optO_val _ (o c)]; exact congrArg (fun q : X.𝓕.T.Par => (q c).1) ho
  have hv : p'.2 = p.2 := funext fun c => congrArg Prod.snd (congrFun hfam c)
  have ha : ∀ e, glPar p'.1 e = glPar p.1 e := fun e => by
    by_cases he : e ∈ (NodedSurface.sigma X.Y).nodes
    · induction e using Sym2.ind with
      | _ u v =>
        obtain ⟨c, x, rfl, rfl⟩ := mem_nodes_sigma.1 he
        have h1 := congrFun (congrArg Prod.fst (congrFun hfam c)) (nodeOf x)
        have h2 : Sym2.map (Sigma.mk c) (nodeOf x).1 = s((⟨c, x.1⟩ : (NodedSurface.sigma X.Y).S), ⟨c, (partner x).1⟩) := by rw [nodeOf_eq]; rfl
        exact (congrArg (glPar p'.1) h2).symm.trans (h1.trans (congrArg (glPar p.1) h2))
    · have h3 : ∀ x : (GSp δ X.hB X.N) 0, glPar x e = 0 := fun x => by
        rw [glPar, dif_neg (by rintro ⟨z, hz⟩; exact he (hz ▸ z.2.1)), dif_neg fun h => he h.1]
      rw [h3, h3]
  have hf : ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1), floorIndex p'.1.1 (X.B.floor y) = floorIndex p.1.1 (X.B.floor y) := fun y hy => by
    have h1 := Φ.floor (pr p y)
    rw [hΦ y hy] at h1
    exact (glueBuilding_floor _ (mem_glueDom hp') (hd y hy)).symm.trans (h1.trans (glueBuilding_floor _ (mem_glueDom hp) hy))
  have hf' : ∀ i ≤ X.B.top, floorIndex p'.1.1 i = floorIndex p.1.1 i := fun i hi => by
    obtain ⟨x, rfl⟩ := X.hB.isShape.floor_surj i hi
    obtain ⟨y, hy, h1⟩ := BuildingData.exists_mem_dom (𝒟 := X.𝓕.𝔅.𝒟) (a := gluePar p.1) X.hB.floor_const x
    rw [← h1]; exact hf y hy
  obtain ⟨s, hs⟩ := Φ.comm_a
  refine (eq_of_glued hp hp' (X.𝓕.agrees_parO p) hv ha (fun z hz => ?_) (c := s) hf' fun q hq hq' => ?_).1
  · have h1 : (gluePar p.1).at' z.1.1 = 0 := by
      rw [gluePar_at_nodes (mem_glueDom hp) z.2.1, gluingConst_eq_zero_iff, glPar_iface_eq_zero_iff (mem_glueDom hp) z]; exact hz
    exact angle_eq_of_iso hp hp' Φ hd hΦ z h1 (hpar ▸ h1)
  · -- the values
    have h1 : pr p q ∉ (glueBuilding X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO p) p.1).punct := fun h => hq' ((glueBuilding_mem_punct (mem_glueDom hp) hq).1 h)
    have h1' : pr p' q ∉ (glueBuilding X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO p') p'.1).punct := fun h => hq' ((glueBuilding_mem_punct (mem_glueDom hp') (hd q hq)).1 h)
    have e1 : glueAt X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO p) p'.1 q = glueMap X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO p') p'.1 (pr p' q) :=
      (glueMap_proj X.𝓕.𝔅 X.L _ X.hβ _ (hd q hq)).trans (glueMap_proj X.𝓕.𝔅 X.L _ X.hβ _ (hd q hq)).symm
    have h2 := hs (pr p q) h1
    have h3 := Φ.comm_u (pr p q) h1
    have h4 : (glued p hp).data.floor (pr p q) = floorIndex p.1.1 (X.B.floor q) := glueBuilding_floor _ (mem_glueDom hp) hq
    rw [hΦ q hq] at h2 h3
    rw [h4] at h2
    rw [e1]
    refine Prod.ext h2 ?_
    have h5 := (emb_glueQ _ (mem_range hp' _ h1')).symm.trans ((congrArg X.L.emb h3).trans (emb_glueQ _ (mem_range hp _ h1)))
    exact h5

/-! ## 3. Limits of isomorphisms -/

section Limits

variable [CompactSpace Q] {ι : Type} {𝒰 : Ultrafilter ι} {p p' : ι → X.Sp 0} (hp : ∀ n, p n ∈ X.O) (hp' : ∀ n, p' n ∈ X.O) (hl : Tendsto p 𝒰 (𝓝 X.center)) (hl' : Tendsto p' 𝒰 (𝓝 X.center))
  (Φ : ∀ n, Building.Iso (glued (p n) (hp n)) (glued (p' n) (hp' n)))

theorem parO_center : X.𝓕.parO X.center = 0 := funext fun c => Subtype.ext ((optO_val _ ((goodAt X.center_mem).param c)).trans (X.𝓕.famPar_zero X.v₀ c))

theorem glueSeq (hp : ∀ n, p n ∈ X.O) (hl : Tendsto p 𝒰 (𝓝 X.center)) :
    GlueSeq X.β X.L 𝒰 (k₀ := fun c => (X.𝓕.S.G c).𝔡.j (X.𝓕.parO X.center c).1.2) (X.𝓕.agrees_parO X.center) (fun n => X.𝓕.agrees_parO (p n)) (fun n => (p n).1) X.center.1 := by
  have ho : Tendsto (fun n => X.𝓕.parO (p n)) 𝒰 (𝓝 (X.𝓕.parO X.center)) := by rw [parO_center]; exact (BuildingFamily.tendsto_parO X.v₀).comp hl
  exact X.𝓕.glueSeq (hβ := X.hβ) (R := X.R) ho ((continuous_fst.tendsto X.center).comp hl) (tgtDom_of_mem X.center_mem) (mem_O_iff.1 X.center_mem).1.2.2.2.1 (fun n => tgtDom_of_mem (hp n)) fun n => (mem_O_iff.1 (hp n)).1.2.2.2.1

variable (𝒰) in
/-- The points `y_n → y` of `S` are lifts of points of the glued surfaces of `p_n`, also in the necks. -/
def Lifts (p : ι → X.Sp 0) (c : X.I) (y : (X.Y c).S) (q : ι → (X.Y c).S) : Prop :=
  IsLift 𝒰 (X.𝓕.𝔅.𝒟 c) (gluePar X.center.1 c) (fun n => gluePar (p n).1 c) (fun n => (X.𝓕.𝔅.𝒟 c).proj (gluePar (p n).1 c) (q n)) ((X.𝓕.𝔅.𝒟 c).proj (gluePar X.center.1 c) y) y q

theorem Lifts.mem_dom {c : X.I} {y : (X.Y c).S} {q : ι → (X.Y c).S} (h : Lifts 𝒰 p c y q) : ∀ᶠ n in 𝒰, (⟨c, q n⟩ : (NodedSurface.sigma X.Y).S) ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar (p n).1) := h.mem

theorem lifts_of_notMem_union (p : ι → X.Sp 0) {c : X.I} {y : (X.Y c).S} (hy : y ∉ (X.𝓕.S.G c).𝒟.union) {q : ι → (X.Y c).S} (hq : Tendsto q 𝒰 (𝓝 y)) : Lifts 𝒰 p c y q :=
  isLift_of_notMem_union (by rw [X.𝓕.discs]; exact hy) hq

theorem pr_center_injective : Injective (pr X.center) := fun y y' h => by
  obtain ⟨Φ, hΦ⟩ := X.exists_isoCenter
  exact Φ.φ.φ.injective ((hΦ y).trans (h.trans (hΦ y').symm))

include hl hl' in
/-- **Isomorphisms `Φ_n : Ψ(p_n) → Ψ(p'_n)`, `p_n, p'_n → p₀`, converge to an automorphism `f` of the building at the centre**: if `y_n → y`, then `Φ_n([y_n]) = [y'_n]` with `y'_n → f(y)`, also in the
necks. -/
theorem exists_limit_aut : ∃ f : X.Aut, ∀ c y q, Lifts 𝒰 p c y q → ∃ c' y' q', f.φ.φ ⟨c, y⟩ = ⟨c', y'⟩ ∧ Lifts 𝒰 p' c' y' q' ∧ ∀ᶠ n in 𝒰, (Φ n).φ.φ (pr (p n) ⟨c, q n⟩) = pr (p' n) ⟨c', q' n⟩ := by
  obtain ⟨F, h1, -, h2⟩ := GlueSeq.exists_limit_iso X.hβ X.hβ (glueSeq hp hl) (glueSeq hp' hl') (isBuilding X.center_mem) (isBuilding X.center_mem) (Eventually.of_forall fun n => isBuilding (hp n))
    (Eventually.of_forall fun n => isBuilding (hp' n)) (fun n => (Φ n).φ) (Eventually.of_forall fun n => (Φ n).rel)
  obtain ⟨Φ₀, hΦ₀⟩ := X.exists_isoCenter
  let F' : Building.Iso (glued X.center X.center_mem) (glued X.center X.center_mem) := Building.Iso.ofRel (α := glued X.center X.center_mem) (β := glued X.center X.center_mem) F h1
  refine ⟨(Φ₀.trans F').trans Φ₀.symm, fun c y q hq => ?_⟩
  obtain ⟨c', t', ξ', y', q', h3, h4, h5⟩ := h2 c _ _ y q hq
  have e1 : (⟨c', ξ'⟩ : (MultiDisks.glued X.𝓕.𝔅.𝒟 (gluePar X.center.1) (X.𝓕.agrees_parO X.center)).S) = pr X.center ⟨c', y'⟩ := congrArg (Sigma.mk c') h5.proj.symm
  refine ⟨c', y', q', ?_, ⟨h5.dom, rfl, h5.lim, h5.mem, Eventually.of_forall fun _ => rfl, h5.node⟩, ?_⟩
  · refine Φ₀.φ.φ.injective ((Φ₀.φ.φ.apply_symm_apply _).trans ?_)
    exact (congrArg F.φ (hΦ₀ ⟨c, y⟩)).trans (h4.trans (e1.trans (hΦ₀ ⟨c', y'⟩).symm))
  · filter_upwards [h3, h5.eq] with n h6 h7
    exact h6.trans (congrArg (Sigma.mk c') h7)

/-- The points of `P` are finitely many and are not special. -/
theorem pts_finite : X.P.Finite := X.pts_eq ▸ X.K.pts.finite_toSet

theorem pts_disjoint : Disjoint X.P X.B.special := Set.disjoint_left.2 fun z hz h => (X.con z (Finset.mem_coe.1 (X.pts_eq.symm.subset hz))).1 h

/-- An automorphism of the building maps the complement of the discs to itself. -/
theorem notMem_union_aut (f : X.Aut) {c c' : X.I} {y : (X.Y c).S} {y' : (X.Y c').S} (h : f.φ.φ ⟨c, y⟩ = ⟨c', y'⟩) (hy : y' ∉ (X.𝓕.S.G c').𝒟.union) : y ∉ (X.𝓕.S.G c).𝒟.union := fun hu => by
  set G := isoMulti f (X.hP f) with hG
  obtain rfl : G.perm c = c' := G.perm_eq h
  have h1 : (G.pieceTo rfl).φ y = y' := sigma_mk_injective (β := fun c => (X.Y c).S) ((G.app_eq_pieceTo rfl y).symm.trans h)
  refine hy ?_
  rw [← X.𝓕.S.mapsDisks (G.pieceTo rfl)]
  exact ⟨y, hu, h1⟩

/-- The map of the pieces: if `f(y) = y'` lies on the piece `c'`, then `f` maps the piece `c` of `y` to `c'` by a continuous map. -/
theorem exists_pieceMap (f : X.Aut) {c c' : X.I} {y : (X.Y c).S} {y' : (X.Y c').S} (h : f.φ.φ ⟨c, y⟩ = ⟨c', y'⟩) :
    ∃ G : (X.Y c).S → (X.Y c').S, Continuous G ∧ G y = y' ∧ ∀ q, f.φ.φ ⟨c, q⟩ = ⟨c', G q⟩ := by
  set G := isoMulti f (X.hP f) with hG
  obtain rfl : G.perm c = c' := G.perm_eq h
  exact ⟨(G.pieceTo rfl).φ, (G.pieceTo rfl).φ.continuous, sigma_mk_injective (β := fun c => (X.Y c).S) ((G.app_eq_pieceTo rfl y).symm.trans h), fun q => G.app_eq_pieceTo rfl q⟩

include hl hl' in
/-- **For large `n` the isomorphisms `Φ_n` are given by one automorphism `f`** of the building at the centre: `p'_n = f ∗ p_n` and `Φ_n([y]) = [f(y)]`. -/
theorem exists_aut_eventually : ∃ f : X.Aut, ∀ᶠ n in 𝒰, p' n = act f (p n) ∧ ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar (p n).1), (Φ n).φ.φ (pr (p n) y) = pr (p' n) (f.φ.φ y) := by
  classical
  obtain ⟨f, hf⟩ := exists_limit_aut hp hp' hl hl' Φ
  obtain ⟨f', hf'⟩ := exists_limit_aut hp' hp hl' hl fun n => (Φ n).symm
  refine ⟨f, ?_⟩
  -- the isomorphisms `Φ_n ∘ Ψ(f, p_n)⁻¹ : Ψ(f ∗ p_n) → Ψ(p'_n)`
  have hq : ∀ n, act f (p n) ∈ X.O := fun n => act_mem f (hp n)
  have hql : Tendsto (fun n => act f (p n)) 𝒰 (𝓝 X.center) := by
    have h1 := (continuous_of_isScSmooth (isScSmooth_act f)).tendsto X.center
    rw [act_center] at h1
    exact h1.comp hl
  have hΨ : ∀ n, ∃ Ψ : Building.Iso (glued (p n) (hp n)) (glued (act f (p n)) (hq n)), ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar (p n).1), Ψ.φ.φ (pr (p n) y) = pr (act f (p n)) (f.φ.φ y) := fun n =>
    BuildingFamily.exists_canonIso X.h₀ X.hP X.hL f (mem_glueDom (hp n)) (goodAt (hp n)).param X.hβ (mem_range (hp n)) (isBuilding (hp n)) (isBuilding (hq n))
  choose Ψ hΨ using hΨ
  let Φ' : ∀ n, Building.Iso (glued (act f (p n)) (hq n)) (glued (p' n) (hp' n)) := fun n => (Ψ n).symm.trans (Φ n)
  have hΦ' : ∀ n, ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar (p n).1), (Φ' n).φ.φ (pr (act f (p n)) (f.φ.φ y)) = (Φ n).φ.φ (pr (p n) y) := fun n y hy =>
    congrArg (Φ n).φ.φ ((congrArg (Ψ n).φ.φ.symm (hΨ n y hy).symm).trans ((Ψ n).φ.φ.symm_apply_apply _))
  have hS : ∀ n, ∃ S : BuildingFamily.StartIso X.𝓕 X.𝓕 X.L X.L X.β X.β id (act f (p n)) (p' n), ∀ c, ∀ y c' y', (Φ' n).φ.φ (pr (act f (p n)) ⟨c, y⟩) = pr (p' n) ⟨c', y'⟩ ↔
      S.ψ.φ (X.𝓕.T.pr (X.𝓕.parO (act f (p n))) c y) = X.𝓕.T.pr (X.𝓕.parO (p' n)) c' y' := fun n =>
    BuildingFamily.exists_startIso X.hβ X.hβ (fun _ => rfl) (mem_glueDom (hq n)) (mem_glueDom (hp' n)) (goodAt (hq n)).param (goodAt (hp' n)).param (isBuilding (hq n)) (isBuilding (hp' n)) (mem_range (hq n))
      (mem_range (hp' n)) (Φ' n)
  choose S hS using hS
  have hT : FamilySystem.TendsId 𝒰 fun n => (S n).ψ := by
    constructor
    · intro c y hy s hs
      obtain ⟨⟨c₁, x⟩, hx⟩ := f.φ.φ.surjective ⟨c, y⟩
      have hx' : f.symm.φ.φ ⟨c, y⟩ = ⟨c₁, x⟩ := (congrArg f.φ.φ.symm hx.symm).trans (f.φ.φ.symm_apply_apply _)
      obtain ⟨G, g1, g2, g3⟩ := exists_pieceMap f.symm hx'
      have h1 : Lifts 𝒰 p c₁ x fun n => G (s n) := lifts_of_notMem_union p (notMem_union_aut f hx hy) (g2 ▸ (g1.tendsto y).comp hs)
      obtain ⟨c₂, y₂, q', h2, h3, h4⟩ := hf c₁ x _ h1
      have h5 := hx.symm.trans h2
      obtain rfl : c = c₂ := congrArg Sigma.fst h5
      obtain rfl : y = y₂ := sigma_mk_injective (β := fun c => (X.Y c).S) h5
      refine ⟨q', h3.lim, ?_⟩
      filter_upwards [h1.mem_dom, h4] with n h6 h7
      refine (hS n c _ c _).1 (Eq.trans ?_ h7)
      rw [← hΦ' n _ h6]
      refine congrArg _ (congrArg _ ?_)
      exact ((congrArg f.φ.φ (g3 (s n)).symm).trans (f.φ.φ.apply_symm_apply _)).symm
    · intro c y hy s hs
      obtain ⟨c₁, z, q, -, h2, h3⟩ := hf' c y s (lifts_of_notMem_union p' hy hs)
      obtain ⟨c₂, w, r, h4, h5, h6⟩ := hf c₁ z q h2
      have h7 : ∀ᶠ n in 𝒰, (⟨c, s n⟩ : (NodedSurface.sigma X.Y).S) = ⟨c₂, r n⟩ := by
        filter_upwards [h3, h6, h5.mem_dom, hs.eventually ((isClosed_union (𝒟 := (X.𝓕.S.G c).𝒟)).isOpen_compl.mem_nhds hy)] with n a1 a2 a3 a4
        refine MultiDisks.eq_of_proj_eq (X.𝓕.agrees_parO (p' n)) (mem_dom_of_core a4 (p' n)) a3 ?_
        refine Eq.trans ?_ a2
        exact ((congrArg (Φ n).φ.φ a1.symm).trans ((Φ n).φ.φ.apply_symm_apply _)).symm
      obtain ⟨n₀, hn₀⟩ := h7.exists
      obtain rfl : c = c₂ := congrArg Sigma.fst hn₀
      have h8 : ∀ᶠ n in 𝒰, s n = r n := h7.mono fun n h => sigma_mk_injective (β := fun c => (X.Y c).S) h
      obtain rfl : y = w := tendsto_nhds_unique hs (h5.lim.congr' (h8.mono fun n h => h.symm))
      obtain ⟨G, g1, g2, g3⟩ := exists_pieceMap f h4
      refine ⟨fun n => G (q n), g2 ▸ (g1.tendsto z).comp h2.lim, ?_⟩
      filter_upwards [h2.mem_dom, h6, h8] with n a1 a2 a3
      refine (hS n c _ c _).1 ?_
      rw [← g3, hΦ' n _ a1, a2, a3]
  -- the members have the same parameter, and the isomorphism is the identity
  have hA := X.𝓕.anchor_notMem_union X.hB fun i x hx => (X.anchor_spec i x hx).2
  have hα := admissible_markedPieces X.hB (pts_finite (X := X)) pts_disjoint
  have : ∀ c, Fintype (markedPieces X.B X.P c).marks := fun c => (hα c).finite.fintype
  have hsat : ∀ {q : X.Sp 0}, q ∈ X.O → X.K.Sat X.L X.hB q.1.2.2 := fun {q} h => by
    have h1 := (mem_O_iff.1 h).1
    rw [← h1.2.2.2.2]; exact Constraints.sat_kap h1.2.2.1
  have hgood : ∀ᶠ p in 𝓝 (X.𝓕.pZero X.N X.hB X.v₀), X.𝓕.GoodAt X.K X.β X.g p := mem_of_superset (X.isOpen_U.mem_nhds X.center_mem_U) fun p h => X.good p h
  have hfin := BuildingFamily.eventually_parO_eq X.hβ hA hα (isStable_markedPieces X.hB pts_finite pts_disjoint X.stable) X.pts_eq hgood hql hl' (fun n => mem_glueDom (hq n)) (fun n => mem_glueDom (hp' n))
    (fun n => hsat (hq n)) (fun n => hsat (hp' n)) S hT
  filter_upwards [hfin] with n hn
  have h1 : ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar (act f (p n)).1), (Φ' n).φ.φ (pr (act f (p n)) y) = pr (p' n) y := fun ⟨c, y⟩ hy =>
    (hS n c y c y).2 (hn.2 c y ((BuildingFamily.mem_dom_iff_member (glueReg (hq n)) (goodAt (hq n)).param).1 hy))
  refine ⟨eq_of_iso (hq n) (hp' n) (Φ' n) hn.1 h1, fun y hy => ?_⟩
  exact (hΦ' n y hy).symm.trans (h1 _ ((BuildingFamily.mem_dom_smulP X.h₀ X.hP X.hL f (mem_glueDom (hp n)) (goodAt (hp n)).param y).2 hy))

end Limits

/-! ## 4. Fullness -/

variable (X) in
/-- **Fullness near the centre** (11.1): every isomorphism `Φ : Ψ(p) → Ψ(p')`, `p, p' ∈ O` near `p₀`, is `[y] ↦ [f(y)]` for an automorphism `f` of the building at the centre with `p' = f ∗ p`. -/
theorem exists_full_nhds [CompactSpace Q] : ∃ W ∈ 𝓝 X.center, ∀ (p p' : X.Sp 0) (hp : p ∈ X.O) (hp' : p' ∈ X.O), p ∈ W → p' ∈ W → ∀ Φ : Building.Iso (glued p hp) (glued p' hp'),
    ∃ f : X.Aut, p' = act f p ∧ ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1), Φ.φ.φ (pr p y) = pr p' (f.φ.φ y) := by
  by_contra hcon
  push Not at hcon
  have h1 : ∀ n : ℕ, ball X.center (1 / ((n : ℝ) + 1)) ∈ 𝓝 X.center := fun n => ball_mem_nhds _ (by positivity)
  choose p p' hp hp' hW hW' Φ hΦ using fun n => hcon _ (h1 n)
  obtain ⟨𝒰, h𝒰⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have hlim : ∀ q : ℕ → X.Sp 0, (∀ n : ℕ, q n ∈ ball X.center (1 / ((n : ℝ) + 1))) → Tendsto q 𝒰 (𝓝 X.center) := fun q hq =>
    (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (mem_ball.1 (hq n)).le) tendsto_one_div_add_atTop_nhds_zero_nat)).mono_left h𝒰
  obtain ⟨f, hf⟩ := exists_aut_eventually hp hp' (hlim p hW) (hlim p' hW') Φ
  obtain ⟨n, h2, h3⟩ := hf.exists
  obtain ⟨y, hy, h4⟩ := hΦ n f h2
  exact h4 (h3 y hy)

/-- **The automorphism is unique.** -/
theorem aut_unique {p p' : X.Sp 0} {f f' : X.Aut} (h : ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1), pr p' (f.φ.φ y) = pr p' (f'.φ.φ y)) : f = f' :=
  BuildingFamily.canon_faithful X.hP (X.𝓕.agrees_parO p') fun _ _ hy => h _ (MultiDisks.core_subset_dom (mem_dom_of_core hy p))

theorem IsFull.existsUnique (h : X.IsFull) {p p' : X.Sp 0} (hp : p ∈ X.O) (hp' : p' ∈ X.O) (Φ : Building.Iso (glued p hp) (glued p' hp')) :
    ∃! f : X.Aut, p' = act f p ∧ ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1), Φ.φ.φ (pr p y) = pr p' (f.φ.φ y) := by
  obtain ⟨f, h1, h2⟩ := h p p' hp hp' Φ
  exact ⟨f, ⟨h1, h2⟩, fun f' h' => aut_unique (p := p) (p' := p') fun y hy => (h'.2 y hy).symm.trans (h2 y hy)⟩

variable (X) in
/-- **Smaller data are full** (11.2): inside every neighbourhood of the centre there is a parameter set `U` for which the data are full. The other choices do not change. -/
theorem exists_isFull [CompactSpace Q] {W : Set (X.Sp 0)} (hW : W ∈ 𝓝 X.center) :
    ∃ (U : Set (X.Sp 0)) (h1 : IsOpen U) (h2 : X.center ∈ U) (h3 : X.𝓕.IsInvariant X.h₀ X.hP U) (h4 : U ⊆ X.U), U ⊆ W ∧ (X.withU U h1 h2 h3 h4).O = X.O ∩ U ∧ (X.withU U h1 h2 h3 h4).IsFull := by
  obtain ⟨W', hW', hfull⟩ := X.exists_full_nhds
  obtain ⟨U, h1, h2, h3, h4, h5, h6⟩ := X.exists_withU (inter_mem hW hW')
  refine ⟨U, h1, h2, h3, h4, fun p hp => (h5 hp).1, h6, fun p p' hp hp' Φ => ?_⟩
  have k : p ∈ X.O ∩ U := h6 ▸ hp
  have k' : p' ∈ X.O ∩ U := h6 ▸ hp'
  exact hfull p p' k.1 k'.1 (h5 k.2).2 (h5 k'.2).2 Φ

end ChartData

/-- **Every building over a closed manifold has full data for a chart** (11.2): for every cut-off function there are data `X` with `Ψ(p₀) ≅ α` and `X.IsFull`. -/
theorem Building.exists_full_chartData [CompactSpace Q] (δ : WeightSequence J) (α : Building H 3 (δ.δ 0).δ) {β : ℝ → ℝ} (hβ : IsCutoff β) :
    ∃ X : ChartData δ, X.β = β ∧ Nonempty (Building.Iso (bld X.hB) α) ∧ X.B.top = α.data.top ∧ X.IsFull := by
  obtain ⟨X, h1, h2, h3⟩ := Building.exists_chartData δ α hβ
  obtain ⟨U, a1, a2, a3, a4, -, -, h4⟩ := X.exists_isFull univ_mem
  exact ⟨X.withU U a1 a2 a3 a4, h1, h2, h3, h4⟩

open Ellipsoid in
/-- **An example**: over the ellipsoid `S³` with an irrational parameter there are full data for a chart at a building of height two, and `O` contains points with all `r_m > 0`, where the glued
building has height one. -/
theorem exists_full_chartData_ellipsoid {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) :
    ∃ (δ : WeightSequence (ellCJ hb)) (X : ChartData δ), X.B.top = 1 ∧ X.IsFull ∧ ∃ (p : X.Sp 0) (hp : p ∈ X.O), (∀ m, 0 < p.1.1 m) ∧ (ChartData.glued p hp).data.top = 0 := by
  obtain ⟨δ, α, -, -, -, -, htop, -, -⟩ := exists_building_transversal hb hirr
  obtain ⟨X, -, -, h1, h2⟩ := α.exists_full_chartData δ Neck.isCutoff_stdCutoff
  obtain ⟨p, hp, -, hr⟩ := X.exists_pos_mem univ_mem
  refine ⟨δ, X, h1.trans htop, h2, p, hp, hr, ?_⟩
  refine (floorIndex_last (n := X.B.top) (r := p.1.1)).trans ?_
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun m _ => (hr m).ne'

end SFT
