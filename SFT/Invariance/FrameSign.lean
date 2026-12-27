import SFT.Invariance.BoundaryDegree
import SFT.Hamiltonian.FaceGluing
import SFT.Invariance.FaceEquation
import SFT.Lift.UnitSigns

/-!
# The sign of the value of the marked sphere from a frame of the kernel

HWZ, *Polyfold and Fredholm Theory* (2021), 2.2 (tangent maps), Definitions 6.6.2 and 9.3.8; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8.

* `imageVec_eq_scDeriv`: the chain rule for `T f` along an sc-smooth family of points in a chart; `imageVec_eq_of_eventually`: two families along which `f` has the same values have vectors with the same image;
* `exists_clm_imageVec_fiber`: in a chart `T_y f` is the restriction of a continuous linear map;
* `FaceBlock.exists_ker_frame`: at a face, a frame `a` of the kernel at one part gives a frame `(k, D w₁, …, D w_m)` of the kernel, `ρ k = 1`, where the variations `w_i` have the part `a_i`;
* **`FaceBlock.tr_frame_upp`**, **`FaceBlock.tr_frame_low`**: the orientation in this frame, if the operator at the other part is an isomorphism;
* **`degSign_linOr`**, **`bdDeg_linOr`**: the sign of a map on the oriented kernel, and on its boundary, from one frame;
* **`bdDeg_face_upp`**, **`bdDeg_face_low`**: the sign on the boundary of the oriented kernel at a face with two parts, if the operator at one part is an isomorphism, from the sign at the other part.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter Module Polyfold Polyfold.MPolyfold GWMemoir GWMemoir.General

noncomputable section

namespace SFT

universe u

/-! ## 1. The tangent map of a map to a vector space -/

section Value

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {f : X → ULift.{u} W} (hf : P.IsScSmoothMap (manifoldMPolyfold 𝓘(ℝ, W) W Homeomorph.ulift.{u}) f)

include hf in
/-- The map `f` in a chart, composed with a retraction, is sc-smooth. -/
theorem isScSmooth_value {φ : MChart X} (hφ : P.IsChart φ) {R : ScRetraction φ.model.E φ.model.C} (hR : R.retract = φ.model.O) : IsScSmooth (F := ScBanach.const W) R.U (fun e => (f (φ.symm (R e))).down) := by
  have hψ : (manifoldMPolyfold 𝓘(ℝ, W) W Homeomorph.ulift.{u}).IsChart (manifoldChart 𝓘(ℝ, W) Homeomorph.ulift.{u} (OpenPartialHomeomorph.refl W)) := isChart_manifoldChart _ (IsManifold.subset_maximalAtlas rfl)
  have hd : TangentPre.fdom φ f (manifoldChart 𝓘(ℝ, W) Homeomorph.ulift.{u} (OpenPartialHomeomorph.refl W)) = φ.source := inter_eq_left.2 fun _ _ => mem_univ _
  have h1 := TangentPre.isScSmoothRetractMap_coord hf hφ hψ subset_rfl (TangentPre.isOpen_fdom hf φ _)
  rw [hd] at h1
  exact h1.comp_isScSmooth R (hR.trans φ.image_source.symm)

/-- **`T f` in a chart** is the derivative of `f` composed with a retraction. -/
theorem imageVec_eq_retraction {φ : MChart X} (hφ : P.IsChart φ) {R : ScRetraction φ.model.E φ.model.C} (hR : R.retract = φ.model.O) {y : X} (hy : y ∈ φ.source) {α : P.TangentSpace} (hα : P.levelVal 1 (P.tangentProj α) = y) :
    imageVec Homeomorph.ulift.{u} hf α = scDeriv (F := ScBanach.const W) R.U (fun e => (f (φ.symm (R e))).down) (levelLift φ 1 y) (chartVec hφ α) := by
  subst hα
  set ψ := manifoldChart 𝓘(ℝ, W) Homeomorph.ulift.{u} (chartAt W (f (P.levelVal 1 (P.tangentProj α))).down)
  have hψ : (manifoldMPolyfold 𝓘(ℝ, W) W Homeomorph.ulift.{u}).IsChart ψ := isChart_manifoldChart _ (IsManifold.chart_mem_maximalAtlas _)
  have hd : TangentPre.fdom φ f ψ = φ.source := inter_eq_left.2 fun _ _ => mem_univ _
  have h1 := TangentPre.isScSmoothRetractMap_coord hf hφ hψ subset_rfl (TangentPre.isOpen_fdom hf φ ψ)
  rw [hd] at h1
  have hαφ : α ∈ tangentChartSet φ := hy
  have h2 := tangentChartMap_tangentMap hf hφ hψ hαφ (mem_univ _)
  have hR' : R.retract = φ '' φ.source := hR.trans φ.image_source.symm
  rw [hd, retractTangentMap_apply h1 R hR' (φ.image_source.symm ▸ tangentChartMap_mem hφ hαφ), tangentChartMap_fst hφ hαφ] at h2
  exact (imageVec_eq Homeomorph.ulift.{u} hf rfl).trans (congrArg Prod.snd h2)

/-- **In a chart `T_y f` is the restriction of a continuous linear map.** -/
theorem exists_clm_imageVec_fiber {φ : MChart X} (hφ : P.IsChart φ) {y : X} (hy : y ∈ φ.source) : ∃ Λ : φ.model.E 0 →L[ℝ] W, ∀ α : P.TangentSpace, P.levelVal 1 (P.tangentProj α) = y → Λ (chartVec hφ α) = imageVec Homeomorph.ulift.{u} hf α := by
  obtain ⟨R, hR⟩ := φ.model.isScRetract
  exact ⟨scDeriv (F := ScBanach.const W) R.U (fun e => (f (φ.symm (R e))).down) (levelLift φ 1 y), fun α hα => (imageVec_eq_retraction hf hφ hR hy hα).symm⟩

variable {V : ScBanach} {U : Set (V 0)} (hU : IsOpen U) (h0 : (0 : V 0) ∈ U)

include hU h0 in
/-- **The chain rule along a family of points in a chart.** -/
theorem imageVec_eq_scDeriv {φ : MChart X} (hφ : P.IsChart φ) {g : V 0 → φ.model.E 0} (hg : IsScSmooth U g) (hgO : MapsTo g U φ.model.O) {y : X} (hy : y ∈ φ.source) (hg0 : g 0 = φ y) {α : P.TangentSpace} (hα : P.levelVal 1 (P.tangentProj α) = y) {w : V 0}
    (hw : chartVec hφ α = scDeriv U g 0 w) :
    IsSc1 (F := ScBanach.const W) U (fun e => (f (φ.symm (g e))).down) ∧ imageVec Homeomorph.ulift.{u} hf α = scDeriv (F := ScBanach.const W) U (fun e => (f (φ.symm (g e))).down) 0 w := by
  obtain ⟨R, hR⟩ := φ.model.isScRetract
  have hUd := (relOpen_univ hU).isScDomain
  have h1U : (0 : V 1) ∈ V.lvlSet U 1 := by rw [ScBanach.mem_lvlSet, map_zero]; exact h0
  have hgR : ∀ e ∈ U, g e ∈ R.retract := fun e he => hR ▸ hgO he
  have hgU : MapsTo g U R.U := fun e he => R.retract_subset (hgR e he)
  have hs := (isScSmooth_value hf hφ hR).isSc1
  have e0 : levelMap g 1 0 = levelLift φ 1 y := by
    apply φ.model.E.toBase_injective 1
    rw [hg.isSc1.isSc0.toBase_levelMap h1U, map_zero, hg0, P.toBase_levelLift hφ hy (hα ▸ levelVal_mem _)]
  have hc := hg.isSc1.isSc0
  have h2 := scDeriv_comp hUd R.relOpen.isScDomain hg.isSc1 hs hgU h1U
  have h3 : IsSc1 (F := ScBanach.const W) U ((fun e => (f (φ.symm (R e))).down) ∘ g) := ((isScSmooth_value hf hφ hR).comp hUd R.relOpen.isScDomain hg hgU).isSc1
  have h4 : EqOn ((fun e => (f (φ.symm (R e))).down) ∘ g) (fun e => (f (φ.symm (g e))).down) U := fun e he => by
    change (f (φ.symm (R (g e)))).down = _
    rw [R.apply_eq_self_of_mem_retract (hgR e he)]
  have h5 : IsSc1 (F := ScBanach.const W) U (fun e => (f (φ.symm (g e))).down) := (((isScSmooth_value hf hφ hR).comp hUd R.relOpen.isScDomain hg hgU).congr hUd fun e he => h4 he).isSc1
  refine ⟨h5, ?_⟩
  rw [scDeriv_eq_of_eqOn_relOpen (relOpen_univ hU) h5 h3 subset_rfl subset_rfl (fun e he => (h4 he).symm) h1U, h2, e0, imageVec_eq_retraction hf hφ hR hy hα, hw]
  rfl

include hU h0 in
/-- **Two families of points along which `f` has the same values** have, for the same variation, tangent vectors with the same image. -/
theorem imageVec_eq_of_eventually {φ φ' : MChart X} (hφ : P.IsChart φ) (hφ' : P.IsChart φ') {g : V 0 → φ.model.E 0} {g' : V 0 → φ'.model.E 0} (hg : IsScSmooth U g) (hg' : IsScSmooth U g') (hgO : MapsTo g U φ.model.O) (hgO' : MapsTo g' U φ'.model.O)
    {y y' : X} (hy : y ∈ φ.source) (hy' : y' ∈ φ'.source) (hg0 : g 0 = φ y) (hg0' : g' 0 = φ' y') {α α' : P.TangentSpace} (hα : P.levelVal 1 (P.tangentProj α) = y) (hα' : P.levelVal 1 (P.tangentProj α') = y') {w : V 0} (hw : chartVec hφ α = scDeriv U g 0 w)
    (hw' : chartVec hφ' α' = scDeriv U g' 0 w) (h : ∀ᶠ e in 𝓝 (0 : V 0), f (φ.symm (g e)) = f (φ'.symm (g' e))) : imageVec Homeomorph.ulift.{u} hf α = imageVec Homeomorph.ulift.{u} hf α' := by
  obtain ⟨h1, h2⟩ := imageVec_eq_scDeriv hf hU h0 hφ hg hgO hy hg0 hα hw
  obtain ⟨h1', h2'⟩ := imageVec_eq_scDeriv hf hU h0 hφ' hg' hgO' hy' hg0' hα' hw'
  obtain ⟨U', hU's, hU', h0'⟩ := mem_nhds_iff.1 (h.and (hU.mem_nhds h0))
  rw [h2, h2']
  refine congrArg (fun T : V 0 →L[ℝ] (ScBanach.const W) 0 => T w) ?_
  exact scDeriv_eq_of_eqOn_relOpen (relOpen_univ hU') h1 h1' (fun e he => (hU's he).2) (fun e he => (hU's he).2) (fun e he => congrArg ULift.down (hU's he).1) (by rw [ScBanach.mem_lvlSet, map_zero]; exact h0')

end Value

/-! ## 2. The frame of the kernel at a face -/

section Frame

open SFT.Orientation

/-- The frame does not change if the index set is renamed. -/
theorem kerOr_comp_cast {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {T : FredholmOp E F} (hs : Surjective T.1) {n n' : ℕ} (e : n' = n) {a : Fin n → Ker T} (ha : LinearIndependent ℝ a) (hn : n = finrank ℝ (Ker T))
    (ha' : LinearIndependent ℝ (a ∘ Fin.cast e)) (hn' : n' = finrank ℝ (Ker T)) : kerOr hs ha' hn' = kerOr hs ha hn := by
  subst e
  rfl

namespace FaceBlock

variable {V T K Z : Type*} {B : Type} [Fintype B] {X W : B → Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T] [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]
  [∀ b, NormedAddCommGroup (X b)] [∀ b, NormedSpace ℝ (X b)] [∀ b, CompleteSpace (X b)] [∀ b, NormedAddCommGroup (W b)] [∀ b, NormedSpace ℝ (W b)] [∀ b, CompleteSpace (W b)] [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z] [T1Space Z]
  {𝔅 : BlockData V T K (∀ b, X b) (∀ b, W b) Z} {h : T} (𝔉 : FaceBlock 𝔅 h)

include 𝔉 in
/-- **A frame of the kernel at a face from a frame at one part.** Let `S` be related to operators `S_b` which are onto, and `a₁, …, a_m` independent vectors of `ker S_{b₀}`. There are `k ∈ ker S` with `ρ k = 1` and variations `w_i` with `D w_i ∈ ker S`, whose part at `b₀` is `a_i` and whose other parts are `0`; and `k, D w₁, …, D w_m` are independent. -/
theorem exists_ker_frame {S : T →L[ℝ] K} {Sb : ∀ b, X b →L[ℝ] W b} (hS : 𝔅.Related S (ContinuousLinearMap.piMap Sb)) (hs : ∀ b, Surjective (Sb b)) (b₀ : B) {m : ℕ} {a : Fin m → X b₀} (ha : LinearIndependent ℝ a) (ha0 : ∀ i, Sb b₀ (a i) = 0) :
    ∃ (k : T) (w : Fin m → V), S k = 0 ∧ 𝔅.ρ k = 1 ∧ (∀ i, S (𝔅.D (w i)) = 0 ∧ 𝔅.Dp (w i) b₀ = a i ∧ (∀ b, b ≠ b₀ → 𝔅.Dp (w i) b = 0) ∧ 𝔉.a (𝔅.D (w i)) = (0, (𝔅.Dp (w i), 0))) ∧ LinearIndependent ℝ (Fin.cons k (fun i => 𝔅.D (w i)) : Fin (m + 1) → T) := by
  classical
  -- the vector `k`
  obtain ⟨σ, hσ⟩ : ∃ σ, ContinuousLinearMap.piMap Sb σ = -(𝔉.g (S h)).1 := (Surjective.piMap hs) _
  obtain ⟨e, he⟩ := 𝔉.LC_surj (-(𝔉.g (S h)).2)
  have hk : S (𝔉.a.symm (1, (σ, e))) = 0 := by
    apply 𝔉.g.injective
    rw [𝔉.apply hS, 𝔉.a.apply_symm_apply, map_zero]
    change (1 : ℝ) • 𝔉.g (S h) + (ContinuousLinearMap.piMap Sb σ, 𝔉.LC e) = 0
    rw [hσ, he, one_smul]
    exact Prod.ext (add_neg_cancel _) (add_neg_cancel _)
  have hρ : 𝔅.ρ (𝔉.a.symm (1, (σ, e))) = 1 := by rw [← 𝔉.a_fst, 𝔉.a.apply_symm_apply]
  -- the variations
  choose w hw1 hw2 hw3 using fun i => 𝔉.a_symm (Pi.single b₀ (a i))
  have hw0 : ∀ i, 𝔅.Dp (w i) b₀ = a i := fun i => by rw [hw2, Pi.single_eq_same]
  have hwb : ∀ i b, b ≠ b₀ → 𝔅.Dp (w i) b = 0 := fun i b hb => by rw [hw2, Pi.single_eq_of_ne hb]
  have hwS : ∀ i, S (𝔅.D (w i)) = 0 := fun i => by
    refine 𝔅.inj _ ?_ ?_
    · rw [(hS (w i)).1]
      funext b
      change Sb b (𝔅.Dp (w i) b) = 0
      by_cases hb : b = b₀
      · subst hb; rw [hw0, ha0]
      · rw [hwb i b hb, map_zero]
    · rw [(hS (w i)).2, hw3]
  have hwa : ∀ i, 𝔉.a (𝔅.D (w i)) = (0, (𝔅.Dp (w i), 0)) := fun i => by rw [hw1, 𝔉.a.apply_symm_apply, hw2]
  refine ⟨_, w, hk, hρ, fun i => ⟨hwS i, hw0 i, hwb i, hwa i⟩, linearIndependent_finCons.2 ⟨?_, fun hmem => ?_⟩⟩
  · let pr : T →ₗ[ℝ] X b₀ := (LinearMap.proj b₀ : (∀ b, X b) →ₗ[ℝ] X b₀) ∘ₗ LinearMap.fst ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ 𝔉.a.toLinearEquiv.toLinearMap
    have h1 : (pr ∘ fun i => 𝔅.D (w i)) = a := funext fun i => by
      change (𝔉.a (𝔅.D (w i))).2.1 b₀ = a i
      rw [hwa]
      exact hw0 i
    exact LinearIndependent.of_comp pr (by rw [h1]; exact ha)
  · have h1 : Submodule.span ℝ (range fun i => 𝔅.D (w i)) ≤ LinearMap.ker (𝔅.ρ : T →ₗ[ℝ] ℝ) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact 𝔅.ρ_D (w i)
    have h2 : 𝔅.ρ (𝔉.a.symm (1, (σ, e))) = 0 := h1 hmem
    rw [hρ] at h2
    exact one_ne_zero h2

variable {u v : B} (huv : u ≠ v) (hall : ∀ b, b = u ∨ b = v) (hc : 𝔅.constVec = ⊥) {S : FredholmOp T K} {Sb : ∀ b, FredholmOp (X b) (W b)} (hS : 𝔅.Related S.1 (ContinuousLinearMap.piMap fun b => (Sb b).1)) (hs : Surjective S.1) (hsb : ∀ b, Surjective (Sb b).1)
  {T₀ : FredholmOp T K} {Tu : FredholmOp (X u) (W u)} {Tv : FredholmOp (X v) (W v)} {o : Or T₀} {ou : Or Tu} {ov : Or Tv} {j : ℕ} (hg : IsFaceEquation (𝔉.a₂ huv hall) (𝔉.g₂ huv hall) (𝔉.isIso_opC hc) o ou ov j) (cu : Cpt Tu (Sb u)) (cv : Cpt Tv (Sb v)) (cS : Cpt T₀ S)
  {m : ℕ} (hm : m + 1 = finrank ℝ (Ker S))

include hS hs hsb hg hm in
/-- **The orientation at a face, with a kernel at the upper part**: if `S_v` is an isomorphism and `S_u` has the orientation `(-1)^{j_u} a₁ ∧ … ∧ a_m`, then the orientation of `S` is `(-1)^{j + j_u} ε_v` times the frame `(k, D w₁, …, D w_m)`. -/
theorem tr_frame_upp {a : Fin m → Ker (Sb u)} (ha : LinearIndependent ℝ a) (hn : m = finrank ℝ (Ker (Sb u))) {ju : ℕ} (hou : tr cu ou = sgn ju (kerOr (hsb u) ha hn)) (iv : IsIso (Sb v)) :
    ∃ (k : Ker S) (w : Fin m → V) (α : Fin m → Ker S) (hli : LinearIndependent ℝ (Fin.cons k α : Fin (m + 1) → Ker S)), 𝔅.ρ k.1 = 1 ∧ (∀ i, (α i).1 = 𝔅.D (w i) ∧ 𝔅.Dp (w i) u = (a i).1) ∧ tr cS o = sgn (j + (ju + isoExp iv (tr cv ov))) (kerOr hs hli hm) := by
  obtain ⟨k, w, hk, hρ, hw, hli⟩ := 𝔉.exists_ker_frame hS hsb u (a := fun i => (a i).1) (ha.map' (Submodule.subtype _) (Submodule.ker_subtype _)) fun i => (a i).2
  let k' : Ker S := ⟨k, hk⟩
  let α : Fin m → Ker S := fun i => ⟨𝔅.D (w i), (hw i).1⟩
  have hli' : LinearIndependent ℝ (Fin.cons k' α : Fin (m + 1) → Ker S) := by
    refine LinearIndependent.of_comp (Submodule.subtype _) ?_
    convert hli using 1
    funext i
    refine Fin.cases rfl (fun i => rfl) i
  refine ⟨k', w, α, hli', hρ, fun i => ⟨rfl, (hw i).2.1⟩, ?_⟩
  have hc1 : 1 + (m + 0) = m + 1 := by omega
  have hb : LinearIndependent ℝ ((Fin.cons k' α : Fin (m + 1) → Ker S) ∘ Fin.cast hc1) := hli'.comp _ (Fin.cast_injective hc1)
  have h1 := hg.tr_frame (hsb u) (hsb v) cu cv cS (fun x => 𝔉.apply₂ huv hall hc hS (Sb u) (Sb v) rfl rfl x) hs ha hn hou (nv := 0) (av := Fin.elim0) (linearIndependent_empty_type (R := ℝ)) iv.ker (eq_sgn_unitOr iv (tr cv ov)) hb (hc1.trans hm)
    (by
      change 0 < (𝔉.a₂ huv hall k).1
      rw [𝔉.a₂_fst, hρ]; exact one_pos)
    (fun i => by
      have e1 : Fin.cast hc1 (Fin.natAdd 1 (Fin.castAdd 0 i)) = i.succ := Fin.ext (show 1 + (i : ℕ) = i + 1 by omega)
      rw [Function.comp_apply, e1, Fin.cons_succ]
      change ((𝔉.a (𝔅.D (w i))).1, (((𝔉.a (𝔅.D (w i))).2.1 u, (𝔉.a (𝔅.D (w i))).2.1 v), (𝔉.a (𝔅.D (w i))).2.2)) = _
      rw [(hw i).2.2.2]
      exact Prod.ext rfl (Prod.ext (Prod.ext (hw i).2.1 ((hw i).2.2.1 v huv.symm)) rfl))
    fun i => i.elim0
  exact h1.trans (congrArg _ (kerOr_comp_cast hs hc1 hli' hm hb (hc1.trans hm)))

include hS hs hsb hg hm in
/-- **The orientation at a face, with a kernel at the lower part**: if `S_u` is an isomorphism and `S_v` has the orientation `(-1)^{j_v} a₁ ∧ … ∧ a_m`, then the orientation of `S` is `(-1)^{j + j_v} ε_u` times the frame `(k, D w₁, …, D w_m)`. -/
theorem tr_frame_low (iu : IsIso (Sb u)) {a : Fin m → Ker (Sb v)} (ha : LinearIndependent ℝ a) (hn : m = finrank ℝ (Ker (Sb v))) {jv : ℕ} (hov : tr cv ov = sgn jv (kerOr (hsb v) ha hn)) :
    ∃ (k : Ker S) (w : Fin m → V) (α : Fin m → Ker S) (hli : LinearIndependent ℝ (Fin.cons k α : Fin (m + 1) → Ker S)), 𝔅.ρ k.1 = 1 ∧ (∀ i, (α i).1 = 𝔅.D (w i) ∧ 𝔅.Dp (w i) v = (a i).1) ∧ tr cS o = sgn (j + (isoExp iu (tr cu ou) + jv)) (kerOr hs hli hm) := by
  obtain ⟨k, w, hk, hρ, hw, hli⟩ := 𝔉.exists_ker_frame hS hsb v (a := fun i => (a i).1) (ha.map' (Submodule.subtype _) (Submodule.ker_subtype _)) fun i => (a i).2
  let k' : Ker S := ⟨k, hk⟩
  let α : Fin m → Ker S := fun i => ⟨𝔅.D (w i), (hw i).1⟩
  have hli' : LinearIndependent ℝ (Fin.cons k' α : Fin (m + 1) → Ker S) := by
    refine LinearIndependent.of_comp (Submodule.subtype _) ?_
    convert hli using 1
    funext i
    refine Fin.cases rfl (fun i => rfl) i
  refine ⟨k', w, α, hli', hρ, fun i => ⟨rfl, (hw i).2.1⟩, ?_⟩
  have hc1 : 1 + (0 + m) = m + 1 := by omega
  have hb : LinearIndependent ℝ ((Fin.cons k' α : Fin (m + 1) → Ker S) ∘ Fin.cast hc1) := hli'.comp _ (Fin.cast_injective hc1)
  have h1 := hg.tr_frame (hsb u) (hsb v) cu cv cS (fun x => 𝔉.apply₂ huv hall hc hS (Sb u) (Sb v) rfl rfl x) hs (nu := 0) (au := Fin.elim0) (linearIndependent_empty_type (R := ℝ)) iu.ker (eq_sgn_unitOr iu (tr cu ou)) ha hn hov hb (hc1.trans hm)
    (by
      change 0 < (𝔉.a₂ huv hall k).1
      rw [𝔉.a₂_fst, hρ]; exact one_pos)
    (fun i => i.elim0)
    fun i => by
      have e1 : Fin.cast hc1 (Fin.natAdd 1 (Fin.natAdd 0 i)) = i.succ := Fin.ext (show 1 + (0 + (i : ℕ)) = i + 1 by omega)
      rw [Function.comp_apply, e1, Fin.cons_succ]
      change ((𝔉.a (𝔅.D (w i))).1, (((𝔉.a (𝔅.D (w i))).2.1 u, (𝔉.a (𝔅.D (w i))).2.1 v), (𝔉.a (𝔅.D (w i))).2.2)) = _
      rw [(hw i).2.2.2]
      exact Prod.ext rfl (Prod.ext (Prod.ext ((hw i).2.2.1 u huv) (hw i).2.1) rfl)
  exact h1.trans (congrArg _ (kerOr_comp_cast hs hc1 hli' hm hb (hc1.trans hm)))

end FaceBlock

end Frame

/-! ## 3. The sign from a frame -/

section FrameDegree

/-- **The sign of a map from one frame** of the tangent space on which its determinant does not vanish. -/
theorem degSign_of_frame {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} {m : ℕ} (hm : 0 < m) {y : X} {L : Set P.TangentSpace} {O : Set (Fin m → P.TangentSpace)} (hO : P.IsOrientedAt y ⟨m, L, O⟩) {φ : MChart X} (hφ : P.IsChart φ) (hyφ : y ∈ φ.source)
    {T : P.TangentSpace → EuclideanSpace ℝ (Fin m)} {Λ : φ.model.E 0 →L[ℝ] EuclideanSpace ℝ (Fin m)} (hΛ : ∀ α, P.levelVal 1 (P.tangentProj α) = y → Λ (chartVec hφ α) = T α) {v : Fin m → P.TangentSpace} (hv : ∀ k, v k ∈ L) (h0 : (stdVol m fun k => T (v k)) ≠ 0) {j : ℕ} (hj : v ∈ O ↔ Even j) :
    (degSign T O : ℝ) = (-1) ^ j * SignType.sign (stdVol m fun k => T (v k)) := by
  classical
  have hinj : InjOn T L := by
    obtain ⟨N₀, hN₀, hfin, hrank, -⟩ := hO.isChartOrientation hφ hyφ
    have hmem : ∀ α ∈ L, chartVec hφ α ∈ N₀ := fun α hα => by rw [← SetLike.mem_coe, hN₀]; exact ⟨α, hα, rfl⟩
    let Λ₀ : N₀ →ₗ[ℝ] EuclideanSpace ℝ (Fin m) := (Λ : φ.model.E 0 →ₗ[ℝ] EuclideanSpace ℝ (Fin m)).comp N₀.subtype
    have h1 : Submodule.span ℝ (range fun k => T (v k)) = ⊤ := ((EuclideanSpace.basisFun (Fin m) ℝ).toBasis.is_basis_iff_det.2 (isUnit_iff_ne_zero.2 (by rwa [stdVol_apply] at h0))).2
    have h2 : LinearMap.range Λ₀ = ⊤ := by
      rw [eq_top_iff, ← h1, Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact ⟨⟨_, hmem _ (hv k)⟩, hΛ _ (hO.1 _ (hv k))⟩
    have h3 : Injective Λ₀ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hrank.trans finrank_euclideanSpace_fin.symm)).2 (LinearMap.range_eq_top.1 h2)
    intro α hα β hβ he
    have h4 : (⟨_, hmem α hα⟩ : N₀) = ⟨_, hmem β hβ⟩ := h3 ((hΛ α (hO.1 α hα)).trans (he.trans (hΛ β (hO.1 β hβ)).symm))
    exact chartVec_injOn hφ hyφ (hO.1 α hα) (hO.1 β hβ) (congrArg Subtype.val h4)
  rw [degSign_eq hm hO hφ hyφ (fun α hα => hΛ α (hO.1 α hα)) hinj hv h0 (Classical.propDecidable _)]
  congr 1
  by_cases h1 : Even j
  · rw [if_pos (hj.2 h1), h1.neg_one_pow]
  · rw [if_neg (mt hj.1 h1), (Nat.not_even_iff_odd.1 h1).neg_one_pow]

open SFT.Orientation Polyfold.SBLocalization Linearization15 StrongBundle

variable {A : SEP.{u}} {f : A.Obj → A.W} {x : A.X.PObj.Level 1} {L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}} (hf : A.B.IsScFredholmSection f) (hys : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (o : Orx f hf (A.X.PObj.levelVal 1 x) hys)
  {p : ChartPoint A.B (A.X.PObj.levelVal 1 x)} {S : ↥p.T →L[ℝ] ↥p.K} (hS : S ∈ p.linSet f) (hr : Reads p L S) (hs : Surjective S)

include hr in
/-- **The frames of the oriented kernel**: a frame `v` is positive if and only if the orientation of `det S` is an even multiple of the one of `v`. -/
theorem exists_frames_linOr {n : ℕ} {a : Fin n → Ker (ptOpr hf p hS)} (ha : LinearIndependent ℝ a) (hn : n = finrank ℝ (Ker (ptOpr hf p hS))) {j : ℕ} (hj : readOr hf hys o hS = sgn j (kerOr (T := ptOpr hf p hS) hs ha hn))
    {v : Fin n → A.X.PObj.TangentSpace} (hv : ∀ i, A.X.PObj.levelVal 1 (A.X.PObj.tangentProj (v i)) = A.X.PObj.levelVal 1 x) (hav : ∀ i, ((a i).1 : p.c.φ.model.E 0) = chartVec p.c.isChart (v i)) :
    ∃ O, linOr hf hys o L = ⟨n, kerTan p S, O⟩ ∧ (∀ i, v i ∈ kerTan p S) ∧ (v ∈ O ↔ Even j) := by
  have := p.finiteDimensional_of_mem_linSet hf hS rfl
  have hn' := finrank_map_ker hf hS hn
  have hvT : ∀ i, v i ∈ kerTan p S := fun i => ⟨hv i, by rw [← hav]; exact ⟨(a i).1, (a i).2, rfl⟩⟩
  refine ⟨_, linOr_eq_mk hf hys o hS hr hs hn', hvT, ?_⟩
  refine (mem_frames_iff hf p ((orPt A.B _ hys).orTransfer p hf hys o) hS hs hn' hvT ha hav hn (coker_of_surjective (T := ptOpr hf p hS) hs)).trans ?_
  change readOr hf hys o hS = kerOr (T := ptOpr hf p hS) hs ha hn ↔ _
  rw [hj]
  refine ⟨fun h => ?_, fun h => sgn_of_even h _⟩
  by_contra h1
  obtain ⟨i, rfl⟩ := Nat.not_even_iff_odd.1 h1
  rw [add_comm, ← sgn_sgn, sgn_of_even (even_two_mul i)] at h
  exact sgn_one_ne _ h

variable (hsec : A.B.HasScPlusSectionsThrough) {m : ℕ} (hm : 0 < m) {T : A.X.PObj.TangentSpace → EuclideanSpace ℝ (Fin m)} {Λ : p.c.φ.model.E 0 →L[ℝ] EuclideanSpace ℝ (Fin m)}
  (hΛ : ∀ α, A.X.PObj.levelVal 1 (A.X.PObj.tangentProj α) = A.X.PObj.levelVal 1 x → Λ (chartVec p.c.isChart α) = T α)
  {v : Fin m → A.X.PObj.TangentSpace} (hv : ∀ i, A.X.PObj.levelVal 1 (A.X.PObj.tangentProj (v i)) = A.X.PObj.levelVal 1 x) (h0 : (stdVol m fun k => T (v k)) ≠ 0)

include hsec hm hΛ hv h0 hr in
/-- **The sign of `T` on the oriented kernel** from a frame of the kernel. -/
theorem degSign_linOr {a : Fin m → Ker (ptOpr hf p hS)} (ha : LinearIndependent ℝ a) (hn : m = finrank ℝ (Ker (ptOpr hf p hS))) {j : ℕ} (hj : readOr hf hys o hS = sgn j (kerOr (T := ptOpr hf p hS) hs ha hn)) (hav : ∀ i, ((a i).1 : p.c.φ.model.E 0) = chartVec p.c.isChart (v i)) :
    ∃ O, linOr hf hys o L = ⟨m, kerTan p S, O⟩ ∧ (degSign T O : ℝ) = (-1) ^ j * SignType.sign (stdVol m fun k => T (v k)) := by
  obtain ⟨O, h1, h2, h3⟩ := exists_frames_linOr hf hys o hS hr hs ha hn hj hv hav
  have hO := isOrientedAt_linOr hf hys hsec o L
  rw [h1] at hO
  have hO' := hO.resolve_right fun e => hm.ne' (congrArg (fun g => g.dim) e)
  exact ⟨O, h1, degSign_of_frame hm hO' p.c.isChart p.mem_source hΛ h2 h0 h3⟩

include hsec hm hΛ hv h0 hr in
/-- **The sign of `T` on the boundary of the oriented kernel** from a frame of the kernel, whose first vector is outward and whose other vectors are in the reduced tangent space. -/
theorem bdDeg_linOr (hd : A.X.PObj.degIndex (A.X.PObj.levelVal 1 x) = 1) (hcod : A.X.PObj.HasReducedCodim (A.X.PObj.levelVal 1 x) 1 (linOr hf hys o L)) {k : Ker (ptOpr hf p hS)} {a : Fin m → Ker (ptOpr hf p hS)} (ha : LinearIndependent ℝ (Fin.cons k a : Fin (m + 1) → Ker (ptOpr hf p hS)))
    (hn : m + 1 = finrank ℝ (Ker (ptOpr hf p hS))) {j : ℕ} (hj : readOr hf hys o hS = sgn j (kerOr (T := ptOpr hf p hS) hs ha hn)) {κ : A.X.PObj.TangentSpace} (hκ : A.X.PObj.levelVal 1 (A.X.PObj.tangentProj κ) = A.X.PObj.levelVal 1 x) (hκo : ¬ A.X.PObj.IsInwardVec (A.X.PObj.levelVal 1 x) κ)
    (hkκ : (k.1 : p.c.φ.model.E 0) = chartVec p.c.isChart κ) (hav : ∀ i, ((a i).1 : p.c.φ.model.E 0) = chartVec p.c.isChart (v i)) (hred : ∀ i, A.X.PObj.IsReducedVec (A.X.PObj.levelVal 1 x) (v i)) :
    (bdDeg T (linOr hf hys o L) : ℝ) = (-1) ^ j * SignType.sign (stdVol m fun k => T (v k)) := by
  obtain ⟨O, h1, h2, h3⟩ := exists_frames_linOr hf hys o hS hr hs ha hn hj (v := Fin.cons κ v) (Fin.cases hκ hv) (Fin.cases hkκ hav)
  have hO := isOrientedAt_linOr hf hys hsec o L
  rw [h1] at hO hcod ⊢
  have hO' := hO.resolve_right fun e => Nat.succ_ne_zero m (congrArg (fun g => g.dim) e)
  have hadm := isBoundaryAdmissible_of_degIndex hd hO' hcod
  have h4 := boundaryOp_eq hO' hadm (h2 0) hκo
  have h5 := isOrientedAt_boundaryOp hO' hadm
  rw [h4] at h5
  have h6 : ∀ i, v i ∈ A.X.PObj.boundaryCarrier (kerTan p S) := fun i => ⟨h2 i.succ, by
    unfold IsReducedTangent
    rw [hv i]
    exact hred i⟩
  rw [bdDeg_eq_degSign h4]
  exact degSign_of_frame hm h5 p.c.isChart p.mem_source hΛ h6 h0 ⟨fun h => h3.1 h.2, fun h => ⟨h6, h3.2 h⟩⟩

end FrameDegree

/-! ## 4. The sign at a face from the sign at one part -/

section Part

open SFT.Orientation Polyfold.SBLocalization Linearization15 StrongBundle

variable {A : SEP.{u}} {f : A.Obj → A.W} {x : A.X.PObj.Level 1} {B : Type} [Fintype B] {xb : B → A.X.PObj.Level 1} {Y : Type} {G : Y → ScBanach} (𝔤 : PartGerm A f x xb G) (hx : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (hxb : ∀ b, A.X.PObj.levelVal 1 (xb b) ∈ A.X.PObj.smoothSet)

omit [Fintype B] in
/-- The vector of a variation, as a tangent vector at `x`. -/
theorem exists_tangent (w : 𝔤.V 0) : ∃ α : A.X.PObj.tangentFiber x, chartVec 𝔤.c.isChart α.1 = (𝔤.dg hx w).1 ∧ A.X.PObj.IsReducedVec (A.X.PObj.levelVal 1 x) α.1 := by
  obtain ⟨α, hα⟩ := exists_fiberCoord_scDeriv 𝔤.isOpen 𝔤.zero_mem 𝔤.mem 𝔤.smooth_g 𝔤.maps_g 𝔤.g_zero w
  refine ⟨α, hα, ?_⟩
  obtain ⟨n, W, T, hT⟩ := 𝔤.c.φ.model.isPartialQuadrant
  refine (isReducedVec_iff (⟨𝔤.c.φ, 𝔤.c.isChart, 𝔤.mem, n, W, T, hT⟩ : A.X.PObj.PresentedChart (A.X.PObj.levelVal 1 x)) (congrArg _ α.2)).2 ?_
  change fiberCoord 𝔤.c.isChart 𝔤.mem α ∈ _
  rw [hα]
  exact 𝔤.reduced w n W T hT

omit [Fintype B] in
/-- The part at `x_b` of the vector of a variation, as a tangent vector at `x_b`. -/
theorem exists_tangent_part (b : B) (w : 𝔤.V 0) : ∃ β : A.X.PObj.tangentFiber (xb b), chartVec (𝔤.cb b).isChart β.1 = (𝔤.dgb hxb b w).1 :=
  exists_fiberCoord_scDeriv 𝔤.isOpen 𝔤.zero_mem (𝔤.memb b) (𝔤.smooth_gb b) (𝔤.maps_gb b) (𝔤.gb_zero b) w

variable (hf : A.B.IsScFredholmSection f) (hsec : A.B.HasScPlusSectionsThrough) (o : Orx f hf (A.X.PObj.levelVal 1 x) hx) {L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}} {S : ↥(𝔤.point hx).T →L[ℝ] ↥(𝔤.point hx).K} (hS : S ∈ (𝔤.point hx).linSet f) (hr : Reads (𝔤.point hx) L S) (hs : Surjective S)
  (hd : A.X.PObj.degIndex (A.X.PObj.levelVal 1 x) = 1) (hcod : A.X.PObj.HasReducedCodim (A.X.PObj.levelVal 1 x) 1 (linOr hf hx o L))
  {b₀ : B} (ob : Orx f hf (A.X.PObj.levelVal 1 (xb b₀)) (hxb b₀)) {Lb : A.X.PObj.tangentFiber (xb b₀) →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 (xb b₀)}} {Sb : ↥(𝔤.pointb hxb b₀).T →L[ℝ] ↥(𝔤.pointb hxb b₀).K} (hSb : Sb ∈ (𝔤.pointb hxb b₀).linSet f) (hrb : Reads (𝔤.pointb hxb b₀) Lb Sb) (hsb : Surjective Sb)
  {m : ℕ} (hm : 0 < m) {F : A.Obj → ULift.{u} (EuclideanSpace ℝ (Fin m))} (hF : A.X.PObj.IsScSmoothMap (manifoldMPolyfold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) Homeomorph.ulift.{u}) F) (hval : ∀ᶠ e in 𝓝 (0 : 𝔤.V 0), F (𝔤.pt e) = F (𝔤.ptb b₀ e))
  (hinj : InjOn (imageVec Homeomorph.ulift.{u} hF) (A.X.PObj.boundaryCarrier (linOr hf hx o L).carrier))

include hr hs hd hcod hrb hm hval hinj hsec in
/-- **The sign at a face from the sign at one part.** Let `(k, D w₁, …, D w_m)` be a frame of `ker S`, `k` outward, where the parts at `b₀` of the variations `w_i` are a frame `a` of `ker S_{b₀}`, and let the values of `F` at `x` and at the part `x_{b₀}` agree along the germ. If the orientations are `(-1)^J`, `(-1)^{j_b}` times those of the frames, then the
sign of `F` on the boundary of the oriented kernel at `x` is `(-1)^{J + j_b}` times the sign on the oriented kernel at `x_{b₀}`. -/
theorem bdDeg_eq_of_part {a : Fin m → Ker (ptOpr hf (𝔤.pointb hxb b₀) hSb)} (ha : LinearIndependent ℝ a) (hn : m = finrank ℝ (Ker (ptOpr hf (𝔤.pointb hxb b₀) hSb))) {jb : ℕ} (hjb : readOr hf (hxb b₀) ob hSb = sgn jb (kerOr (T := ptOpr hf (𝔤.pointb hxb b₀) hSb) hsb ha hn))
    {k : Ker (ptOpr hf (𝔤.point hx) hS)} {w : Fin m → 𝔤.V 0} {α : Fin m → Ker (ptOpr hf (𝔤.point hx) hS)} (hli : LinearIndependent ℝ (Fin.cons k α : Fin (m + 1) → Ker (ptOpr hf (𝔤.point hx) hS))) (hn1 : m + 1 = finrank ℝ (Ker (ptOpr hf (𝔤.point hx) hS)))
    (hk : ∀ κ : A.X.PObj.tangentFiber x, k.1.1 = chartVec 𝔤.c.isChart κ.1 → ¬ A.X.PObj.IsInwardVec (A.X.PObj.levelVal 1 x) κ.1) (hα : ∀ i, (α i).1 = 𝔤.dg hx (w i)) (hαb : ∀ i, 𝔤.dgb hxb b₀ (w i) = (a i).1) {J : ℕ} (hJ : readOr hf hx o hS = sgn J (kerOr (T := ptOpr hf (𝔤.point hx) hS) hs hli hn1)) :
    ∃ O, linOr hf (hxb b₀) ob Lb = ⟨m, kerTan (𝔤.pointb hxb b₀) Sb, O⟩ ∧ (bdDeg (imageVec Homeomorph.ulift.{u} hF) (linOr hf hx o L) : ℝ) = (-1) ^ (J + jb) * degSign (imageVec Homeomorph.ulift.{u} hF) O := by
  classical
  obtain ⟨Λ, hΛ⟩ := exists_clm_imageVec_fiber hF 𝔤.c.isChart 𝔤.mem
  obtain ⟨Λb, hΛb⟩ := exists_clm_imageVec_fiber hF (𝔤.cb b₀).isChart (𝔤.memb b₀)
  choose t ht htr using exists_tangent 𝔤 hx
  choose tb htb using exists_tangent_part 𝔤 hxb b₀
  obtain ⟨κ, hκ⟩ := exists_chartVec_eq (𝔤.point hx) rfl k.1
  have hproj : ∀ α : A.X.PObj.tangentFiber x, A.X.PObj.levelVal 1 (A.X.PObj.tangentProj α.1) = A.X.PObj.levelVal 1 x := fun α => congrArg _ α.2
  have hprojb : ∀ α : A.X.PObj.tangentFiber (xb b₀), A.X.PObj.levelVal 1 (A.X.PObj.tangentProj α.1) = A.X.PObj.levelVal 1 (xb b₀) := fun α => congrArg _ α.2
  -- the values at `x` and at the part
  have hT : ∀ w, imageVec Homeomorph.ulift.{u} hF (t w).1 = imageVec Homeomorph.ulift.{u} hF (tb w).1 := fun w =>
    imageVec_eq_of_eventually hF 𝔤.isOpen 𝔤.zero_mem 𝔤.c.isChart (𝔤.cb b₀).isChart 𝔤.smooth_g (𝔤.smooth_gb b₀) 𝔤.maps_g (𝔤.maps_gb b₀) 𝔤.mem (𝔤.memb b₀) 𝔤.g_zero (𝔤.gb_zero b₀) (hproj _) (hprojb _) (ht w) (htb w) hval
  -- the images of the frame are independent
  obtain ⟨O₁, hO₁, -, -⟩ := exists_frames_linOr hf hx o hS hr hs hli hn1 hJ (v := Fin.cons κ.1 fun i => (t (w i)).1) (Fin.cases (hproj κ) fun i => hproj _) (Fin.cases hκ.symm fun i => (congrArg Subtype.val (hα i)).trans (ht (w i)).symm)
  rw [hO₁] at hinj
  have hli1 : LinearIndependent ℝ fun i => imageVec Homeomorph.ulift.{u} hF (t (w i)).1 := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hαi : LinearIndependent ℝ α := (linearIndependent_finCons.1 hli).1
    have hmem : ∀ v, S (𝔤.dg hx v) = 0 → (t v).1 ∈ A.X.PObj.boundaryCarrier (kerTan (𝔤.point hx) S) := fun v hv => ⟨⟨hproj _, ⟨𝔤.dg hx v, hv, (ht v).symm⟩⟩, by
      unfold IsReducedTangent
      rw [hproj]
      exact htr v⟩
    have h1 : ∀ v, imageVec Homeomorph.ulift.{u} hF (t v).1 = Λ (𝔤.dg hx v).1 := fun v => by rw [← ht, hΛ _ (hproj _)]
    have hsum : ((𝔤.dg hx (∑ i, c i • w i)).1 : 𝔤.c.φ.model.E 0) = ∑ i, c i • ((𝔤.dg hx (w i)).1 : 𝔤.c.φ.model.E 0) := by
      rw [map_sum]
      simp only [map_smul, Submodule.coe_sum, Submodule.coe_smul]
    have h2 : imageVec Homeomorph.ulift.{u} hF (t (∑ i, c i • w i)).1 = imageVec Homeomorph.ulift.{u} hF (t 0).1 := by
      have h5 : Λ (∑ i, c i • ((𝔤.dg hx (w i)).1 : 𝔤.c.φ.model.E 0)) = ∑ i, c i • Λ (𝔤.dg hx (w i)).1 := (_root_.map_sum Λ _ _).trans (Finset.sum_congr rfl fun i _ => _root_.map_smul Λ _ _)
      have h6 : Λ (𝔤.dg hx 0).1 = 0 := (congrArg (fun t : ↥(𝔤.point hx).T => Λ t.1) (map_zero (𝔤.dg hx))).trans (_root_.map_zero Λ)
      refine (h1 _).trans ((congrArg Λ hsum).trans (h5.trans (Eq.trans ?_ ((h1 0).trans h6).symm)))
      rw [← hc]
      exact Finset.sum_congr rfl fun i _ => by rw [h1]
    have hSw : S (𝔤.dg hx (∑ i, c i • w i)) = 0 := by
      rw [map_sum, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul, map_smul, ← hα, show S (α i).1 = 0 from (α i).2, smul_zero]
    have h3 := hinj (hmem _ hSw) (hmem 0 (by rw [map_zero, map_zero])) h2
    have h4 : (𝔤.dg hx (∑ i, c i • w i)).1 = 0 := by rw [← ht, h3, ht, map_zero, Submodule.coe_zero]
    refine Fintype.linearIndependent_iff.1 hαi c (Subtype.ext (Subtype.ext ?_))
    refine Eq.trans ?_ (hsum.symm.trans h4)
    simp only [Submodule.coe_sum, Submodule.coe_smul, hα]
  have h0 : (stdVol m fun i => imageVec Homeomorph.ulift.{u} hF (t (w i)).1) ≠ 0 := by
    rw [stdVol_apply]
    exact ((EuclideanSpace.basisFun (Fin m) ℝ).toBasis.is_basis_iff_det.1 ⟨hli1, hli1.span_eq_top_of_card_eq_finrank' (by simp)⟩).ne_zero
  have e1 : (fun i => imageVec Homeomorph.ulift.{u} hF (t (w i)).1) = fun i => imageVec Homeomorph.ulift.{u} hF (tb (w i)).1 := funext fun i => hT _
  -- the two signs
  have h1 := bdDeg_linOr hf hx o hS hr hs hsec hm hΛ (v := fun i => (t (w i)).1) (fun i => hproj _) h0 hd hcod hli hn1 hJ (hproj κ) (hk κ hκ.symm) hκ.symm (fun i => (congrArg Subtype.val (hα i)).trans (ht (w i)).symm) fun i => htr _
  obtain ⟨O, hO, h2⟩ := degSign_linOr hf (hxb b₀) ob hSb hrb hsb hsec hm hΛb (v := fun i => (tb (w i)).1) (fun i => hprojb _) (by rw [← e1]; exact h0) ha hn hjb fun i => (congrArg Subtype.val (hαb i)).symm.trans (htb (w i)).symm
  refine ⟨O, hO, ?_⟩
  rw [h1, h2, ← e1, ← mul_assoc, pow_add, mul_assoc ((-1 : ℝ) ^ J), ← pow_add, (Even.add_self jb).neg_one_pow, mul_one]

variable {honto : 𝔤.Onto} {ρ : ↥(𝔤.point hx).T →L[ℝ] ℝ} {hρ : ∀ t, ρ t = 0 ↔ ∃ v, 𝔤.dg hx v = t} {h0 : ∀ v, 𝔤.dg hx v = 0 → ∀ b, 𝔤.dgb hxb b v = 0} {h : ↥(𝔤.point hx).T} (𝔉 : FaceBlock (𝔤.blockData hx hxb honto ρ hρ h0) h) (hc : (𝔤.blockData hx hxb honto ρ hρ h0).constVec = ⊥)
  (hρ1 : ∀ (α : A.X.PObj.tangentFiber x) (t : ↥(𝔤.point hx).T), t.1 = chartVec 𝔤.c.isChart α.1 → 0 < ρ t → ¬ A.X.PObj.IsInwardVec (A.X.PObj.levelVal 1 x) α.1)
  {bu bv : B} (huv : bu ≠ bv) (hall : ∀ b, b = bu ∨ b = bv) (ou : Orx f hf (A.X.PObj.levelVal 1 (xb bu)) (hxb bu)) (ov : Orx f hf (A.X.PObj.levelVal 1 (xb bv)) (hxb bv))
  {T₀ : ↥(𝔤.point hx).T →L[ℝ] ↥(𝔤.point hx).K} (hT₀ : T₀ ∈ (𝔤.point hx).linSet f) {Tb₀ : ∀ b, ↥(𝔤.pointb hxb b).T →L[ℝ] ↥(𝔤.pointb hxb b).K} (hTb₀ : ∀ b, Tb₀ b ∈ (𝔤.pointb hxb b).linSet f) {j : ℕ}
  (hg : IsFaceEquation (𝔉.a₂ huv hall) (𝔉.g₂ huv hall) (𝔉.isIso_opC hc) (readOr hf hx o hT₀) (readOr hf (hxb bu) ou (hTb₀ bu)) (readOr hf (hxb bv) ov (hTb₀ bv)) j)
  {Ls : ∀ b, A.X.PObj.tangentFiber (xb b) →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 (xb b)}} {Ss : ∀ b, ↥(𝔤.pointb hxb b).T →L[ℝ] ↥(𝔤.pointb hxb b).K} (hSs : ∀ b, Ss b ∈ (𝔤.pointb hxb b).linSet f) (hrs : ∀ b, Reads (𝔤.pointb hxb b) (Ls b) (Ss b)) (hss : ∀ b, Surjective (Ss b))
  (hrel : (𝔤.blockData hx hxb honto ρ hρ h0).Related S (ContinuousLinearMap.piMap Ss)) (hn1 : m + 1 = finrank ℝ (Ker (ptOpr hf (𝔤.point hx) hS)))

include hr hs hd hcod hm hinj hsec hρ1 hg hrs hss hrel hn1 in
/-- **The sign at a face with an isomorphism below**: `s(L) = (-1)^j s(L_v) s(L_u)`, where `s(L)` and `s(L_u)` compare the oriented kernels with `ℝᵐ` by the derivative of the value `F` of the upper part. -/
theorem bdDeg_face_upp (hval : ∀ᶠ e in 𝓝 (0 : 𝔤.V 0), F (𝔤.pt e) = F (𝔤.ptb bu e)) (iv : IsIso (ptOpr hf (𝔤.pointb hxb bv) (hSs bv))) (hn : m = finrank ℝ (Ker (ptOpr hf (𝔤.pointb hxb bu) (hSs bu)))) :
    ∃ O, linOr hf (hxb bu) ou (Ls bu) = ⟨m, kerTan (𝔤.pointb hxb bu) (Ss bu), O⟩ ∧ bdDeg (imageVec Homeomorph.ulift.{u} hF) (linOr hf hx o L) = (-1) ^ j * degSign (imageVec Homeomorph.ulift.{u} hF) O * isoSign hf (hxb bv) ov (Ls bv) := by
  have hfin := ((𝔤.pointb hxb bu).isFredholm_of_mem_linSet hf (Ss bu) (hSs bu)).finite_ker
  let b : Basis (Fin m) ℝ (Ker (ptOpr hf (𝔤.pointb hxb bu) (hSs bu))) := finBasisOfFinrankEq ℝ _ hn.symm
  obtain ⟨jb, hjb⟩ : ∃ jb, readOr hf (hxb bu) ou (hSs bu) = sgn jb (kerOr (T := ptOpr hf (𝔤.pointb hxb bu) (hSs bu)) (hss bu) b.linearIndependent hn) := (eq_or_eq_sgn (kerOr (T := ptOpr hf (𝔤.pointb hxb bu) (hSs bu)) (hss bu) b.linearIndependent hn) (readOr hf (hxb bu) ou (hSs bu))).elim (fun e => ⟨0, by rw [e, sgn_of_even Even.zero]⟩) fun e => ⟨1, e⟩
  obtain ⟨k, w, α, hli, hk, hα, hJ⟩ := 𝔉.tr_frame_upp huv hall hc (S := ptOpr hf (𝔤.point hx) hS) (Sb := fun b => ptOpr hf (𝔤.pointb hxb b) (hSs b)) hrel hs hss hg (cpt_linSet hf _ (hTb₀ bu) (hSs bu)) (cpt_linSet hf _ (hTb₀ bv) (hSs bv)) (cpt_linSet hf _ hT₀ hS) hn1 b.linearIndependent hn
    ((tr_readOr hf (hxb bu) _ ou (hTb₀ bu) (hSs bu) _).trans hjb) iv
  rw [tr_readOr hf hx _ o hT₀ hS, tr_readOr hf (hxb bv) _ ov (hTb₀ bv) (hSs bv)] at hJ
  obtain ⟨O, hO, h1⟩ := bdDeg_eq_of_part 𝔤 hx hxb hf hsec o hS hr hs hd hcod ou (hSs bu) (hrs bu) (hss bu) hm hF hval hinj b.linearIndependent hn hjb hli hn1 (fun κ hκ => hρ1 κ k.1 hκ (by rw [show ρ k.1 = 1 from hk]; exact one_pos)) (fun i => (hα i).1) (fun i => (hα i).2) hJ
  refine ⟨O, hO, ?_⟩
  have h2 : (bdDeg (imageVec Homeomorph.ulift.{u} hF) (linOr hf hx o L) : ℝ) = (((-1) ^ j * degSign (imageVec Homeomorph.ulift.{u} hF) O * isoSign hf (hxb bv) ov (Ls bv) : ℚ) : ℝ) := by
    rw [h1, isoSign_eq hf (hxb bv) ov (hSs bv) (hrs bv) iv]
    push_cast
    rw [show j + (jb + isoExp iv (readOr hf (hxb bv) ov (hSs bv))) + jb = j + isoExp iv (readOr hf (hxb bv) ov (hSs bv)) + (jb + jb) by ring, pow_add, (Even.add_self jb).neg_one_pow, pow_add]
    ring
  exact_mod_cast h2

include hr hs hd hcod hm hinj hsec hρ1 hg hrs hss hrel hn1 in
/-- **The sign at a face with an isomorphism above**: `s(L) = (-1)^j s(L_u) s(L_v)`, where `s(L)` and `s(L_v)` compare the oriented kernels with `ℝᵐ` by the derivative of the value `F` of the lower part. -/
theorem bdDeg_face_low (hval : ∀ᶠ e in 𝓝 (0 : 𝔤.V 0), F (𝔤.pt e) = F (𝔤.ptb bv e)) (iu : IsIso (ptOpr hf (𝔤.pointb hxb bu) (hSs bu))) (hn : m = finrank ℝ (Ker (ptOpr hf (𝔤.pointb hxb bv) (hSs bv)))) :
    ∃ O, linOr hf (hxb bv) ov (Ls bv) = ⟨m, kerTan (𝔤.pointb hxb bv) (Ss bv), O⟩ ∧ bdDeg (imageVec Homeomorph.ulift.{u} hF) (linOr hf hx o L) = (-1) ^ j * isoSign hf (hxb bu) ou (Ls bu) * degSign (imageVec Homeomorph.ulift.{u} hF) O := by
  have hfin := ((𝔤.pointb hxb bv).isFredholm_of_mem_linSet hf (Ss bv) (hSs bv)).finite_ker
  let b : Basis (Fin m) ℝ (Ker (ptOpr hf (𝔤.pointb hxb bv) (hSs bv))) := finBasisOfFinrankEq ℝ _ hn.symm
  obtain ⟨jb, hjb⟩ : ∃ jb, readOr hf (hxb bv) ov (hSs bv) = sgn jb (kerOr (T := ptOpr hf (𝔤.pointb hxb bv) (hSs bv)) (hss bv) b.linearIndependent hn) := (eq_or_eq_sgn (kerOr (T := ptOpr hf (𝔤.pointb hxb bv) (hSs bv)) (hss bv) b.linearIndependent hn) (readOr hf (hxb bv) ov (hSs bv))).elim (fun e => ⟨0, by rw [e, sgn_of_even Even.zero]⟩) fun e => ⟨1, e⟩
  obtain ⟨k, w, α, hli, hk, hα, hJ⟩ := 𝔉.tr_frame_low huv hall hc (S := ptOpr hf (𝔤.point hx) hS) (Sb := fun b => ptOpr hf (𝔤.pointb hxb b) (hSs b)) hrel hs hss hg (cpt_linSet hf _ (hTb₀ bu) (hSs bu)) (cpt_linSet hf _ (hTb₀ bv) (hSs bv)) (cpt_linSet hf _ hT₀ hS) hn1 iu b.linearIndependent hn
    ((tr_readOr hf (hxb bv) _ ov (hTb₀ bv) (hSs bv) _).trans hjb)
  rw [tr_readOr hf hx _ o hT₀ hS, tr_readOr hf (hxb bu) _ ou (hTb₀ bu) (hSs bu)] at hJ
  obtain ⟨O, hO, h1⟩ := bdDeg_eq_of_part 𝔤 hx hxb hf hsec o hS hr hs hd hcod ov (hSs bv) (hrs bv) (hss bv) hm hF hval hinj b.linearIndependent hn hjb hli hn1 (fun κ hκ => hρ1 κ k.1 hκ (by rw [show ρ k.1 = 1 from hk]; exact one_pos)) (fun i => (hα i).1) (fun i => (hα i).2) hJ
  refine ⟨O, hO, ?_⟩
  have h2 : (bdDeg (imageVec Homeomorph.ulift.{u} hF) (linOr hf hx o L) : ℝ) = (((-1) ^ j * isoSign hf (hxb bu) ou (Ls bu) * degSign (imageVec Homeomorph.ulift.{u} hF) O : ℚ) : ℝ) := by
    rw [h1, isoSign_eq hf (hxb bu) ou (hSs bu) (hrs bu) iu]
    push_cast
    rw [show j + (isoExp iu (readOr hf (hxb bu) ou (hSs bu)) + jb) + jb = j + isoExp iu (readOr hf (hxb bu) ou (hSs bu)) + (jb + jb) by ring, pow_add, (Even.add_self jb).neg_one_pow, pow_add]
    ring
  exact_mod_cast h2

end Part

end SFT
