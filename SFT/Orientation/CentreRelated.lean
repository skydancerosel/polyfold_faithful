import SFT.Orientation.ChangeDeriv
import SFT.Orientation.CentreTrue
import SFT.Orientation.FloorDense
import SFT.Lift.LocallyConstant

/-!
# The derivative of a transition in the variables of the floors

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

* `exists_curve`: an sc-smooth map takes a line through a smooth point in a smooth direction to a curve which is differentiable on the level `1`; the derivative is `Dg`.
* `Perturbation.Change.related_smooth`: the relation between `Dg (q)` and `Df (Dg (q))` for smooth `q`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT StrongBundle MPolyfold
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation Building Polyfold.SBLocalization

/-! ## 1. Curves and density -/

/-- **The image of a line through a smooth point in a smooth direction** is a curve which is differentiable on the level `1`. -/
theorem exists_curve {G F : ScBanach} {W : Set (G 0)} (hW : IsOpen W) {g : G 0 → F 0} (hg : IsScSmooth (E := G) (F := F) W g) {c : G 1} (hc : G.toBase 1 c ∈ W) (hs : G.toBase 1 c ∈ G.smooth) {q : G 0} (hq : q ∈ G.smooth) :
    ∃ (γ : ℝ → F 1) (γ' : F 1), (∀ᶠ t in 𝓝 (0 : ℝ), G.toBase 1 c + t • q ∈ W ∧ F.toBase 1 (γ t) = g (G.toBase 1 c + t • q)) ∧ F.toBase 1 (γ 0) = g (G.toBase 1 c) ∧ HasDerivAt γ γ' 0 ∧
      F.toBase 1 γ' = scDeriv (E := G) (F := F) W g c q := by
  obtain ⟨T, hT⟩ := exists_lineOp hq
  have hd := (relOpen_univ' (V := G) hW).isScDomain
  let ℓ : ℝ → G 0 := fun t => T 0 t + G.toBase 1 c
  have hℓ : IsScSmooth (E := ScBanach.const ℝ) (F := G) univ ℓ :=
    IsScSmooth.comp (isScDomain_univ _) (isScDomain_univ _) (isScSmooth_add_const hs (isScDomain_univ _)) (T.isScSmooth (isScDomain_univ _)) (mapsTo_univ _ _)
  have hℓe : ∀ t, ℓ t = G.toBase 1 c + t • q := fun t => by change T 0 t + _ = _; rw [hT, add_comm]
  have hO : IsOpen (ℓ ⁻¹' W) := hW.preimage (continuous_of_isScSmooth hℓ)
  have hD := (relOpen_univ' (V := ScBanach.const ℝ) hO).isScDomain
  have h0 : (0 : ℝ) ∈ ℓ ⁻¹' W := by change ℓ 0 ∈ W; rw [hℓe, zero_smul, add_zero]; exact hc
  have h1 : IsScSmooth (E := ScBanach.const ℝ) (F := F) (ℓ ⁻¹' W) (g ∘ ℓ) := IsScSmooth.comp hD hd hg (hℓ.of_subset hD (subset_univ _)) fun t ht => ht
  have h2 : ContDiffAt ℝ ∞ (fun t : ℝ => levelMap (E := ScBanach.const ℝ) (F := F) (g ∘ ℓ) 1 t) 0 := (h1.contDiffOn_levelMap_const hD 1).contDiffAt (hO.mem_nhds h0)
  have h3 := (h2.differentiableAt (by simp)).hasDerivAt
  have h4 : ∀ t ∈ ℓ ⁻¹' W, F.toBase 1 (levelMap (E := ScBanach.const ℝ) (F := F) (g ∘ ℓ) 1 t) = g (ℓ t) := fun t ht => (h1.isSc1.isSc0.toBase_levelMap (m := 1) (x := t) (by rw [ScBanach.mem_lvlSet, ScBanach.const_toBase]; exact ht)).trans (congrArg (g ∘ ℓ) (ScBanach.const_toBase ℝ 1 t))
  refine ⟨_, _, ?_, ?_, h3, ?_⟩
  · exact Filter.mem_of_superset (hO.mem_nhds h0) fun t ht => by
      change _ ∧ _
      rw [← hℓe]; exact ⟨ht, h4 t ht⟩
  · rw [h4 0 h0, hℓe, zero_smul, add_zero]
  · have h5 : HasDerivAt (fun t => F.toBase 1 (levelMap (E := ScBanach.const ℝ) (F := F) (g ∘ ℓ) 1 t)) _ 0 := (F.toBase 1).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3
    have h6 : HasDerivAt (fun t => g (ℓ t)) (scDeriv (E := G) (F := F) W g c q) 0 := by
      obtain ⟨b, hb⟩ := (G.mem_smooth_iff).1 hq 1
      have k1 := (hg.isSc1.isSc1With_scDeriv.hasFDerivWithinAt c hc).hasFDerivAt ((hW.preimage (G.toBase 1).continuous).mem_nhds hc)
      have k2 : HasDerivAt (fun t : ℝ => c + t • b) b 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add c
      have k3 := k1.comp_hasDerivAt_of_eq (0 : ℝ) k2 (by rw [zero_smul, add_zero])
      have k4 : (g ∘ G.toBase 1) ∘ (fun t : ℝ => c + t • b) = fun t => g (ℓ t) := funext fun t => by
        rw [hℓe]; exact congrArg g ((map_add _ _ _).trans (congrArg (_ + ·) ((map_smul _ _ _).trans (congrArg (t • ·) hb))))
      rw [k4] at k3
      exact (congrArg (fun z => HasDerivAt (fun t => g (ℓ t)) (scDeriv (E := G) (F := F) W g c z) 0) hb).mp k3
    exact h5.unique (h6.congr_of_eventuallyEq (Filter.mem_of_superset (hO.mem_nhds h0) h4))

/-! ## 2. The values in coordinates -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds

section Values

variable {X X' : ChartData δ}

/-- The derivative of the embedding in the coordinates of `ℝᴺ`. -/
theorem tanMap_emC (X : ChartData δ) (q : Q) (v : E) : tanMap E (emC X.L) q v = crdN X.N ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN X.N) X.L.emb q : E →L[ℝ] RN X.N) v) := by
  have h1 := (crdN X.N).toContinuousLinearMap.hasFDerivAt.hasMFDerivAt.comp q ((X.L.smooth q).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin X.N → ℝ) (fun q => crdN X.N (X.L.emb q)) q = (crdN X.N).toContinuousLinearMap.comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN X.N) X.L.emb q) := h1.mfderiv
  exact congrArg (fun T : E →L[ℝ] Fin X.N → ℝ => T v) h2

/-- `DΘ` on the tangent vectors of the first embedding. -/
theorem fderiv_tanMap {Θ : RN X.N → RN X'.N} (hs : ContDiff ℝ ∞ Θ) (he : ∀ q, Θ (X.L.emb q) = X'.L.emb q) (q : Q) (v : E) :
    fderiv ℝ Θ (X.L.emb q) ((crdN X.N).symm (tanMap E (emC X.L) q v)) = (crdN X'.N).symm (tanMap E (emC X'.L) q v) := by
  have e1 : (crdN X.N).symm (tanMap E (emC X.L) q v) = (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN X.N) X.L.emb q : E →L[ℝ] RN X.N) v := (congrArg _ (tanMap_emC X q v)).trans ((crdN X.N).symm_apply_apply _)
  have e2 : (crdN X'.N).symm (tanMap E (emC X'.L) q v) = (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN X'.N) X'.L.emb q : E →L[ℝ] RN X'.N) v := (congrArg _ (tanMap_emC X' q v)).trans ((crdN X'.N).symm_apply_apply _)
  rw [e1, e2]
  have h1 := (hs.differentiable (by simp) (X.L.emb q)).hasFDerivAt.hasMFDerivAt.comp q ((X.L.smooth q).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : (Θ ∘ X.L.emb) = X'.L.emb := funext he
  rw [h2] at h1
  exact (congrArg (fun T : E →L[ℝ] RN X'.N => T v) h1.mfderiv).symm

/-- **The change of the embedding on the fibres of the bundle** is `g_y`. -/
theorem cvT_tanG (𝒜 : Ambient J (emC X.L)) (𝒜' : Ambient J (emC X'.L)) (e : X.Srf.Iso X'.Srf) {Θ : RN X.N → RN X'.N} (hs : ContDiff ℝ ∞ Θ) (he : ∀ q, Θ (X.L.emb q) = X'.L.emb q) {y : X.Srf.S} (hu : X.B.u y = X'.B.u (e.φ y)) {w : ℝ × (Fin X.N → ℝ)}
    (hw : 𝒜.aP (emC X.L (X.B.u y)) w = w) (r : ℝ) :
    (((cvT X.N w).1 + r, fderiv ℝ Θ (X.L.emb (X.B.u y)) (cvT X.N w).2) : ℝ × RN X'.N) = cvT X'.N (tanG e 𝒜 𝒜' X'.B.u y (w + (r, 0))) := by
  obtain ⟨v, hv⟩ := exists_aP 𝒜 (X.B.u y) w
  rw [hw] at hv
  obtain ⟨s, x⟩ := w
  obtain rfl : x = tanMap E (emC X.L) (X.B.u y) v := congrArg Prod.snd hv
  have h1 : ((s, tanMap E (emC X.L) (X.B.u y) v) + (r, 0) : ℝ × (Fin X.N → ℝ)) = (s + r, tanMap E (emC X.L) (X.B.u y) v) := Prod.ext rfl (add_zero _)
  rw [h1, hu, tanG_apply', cvT_apply, cvT_apply, fderiv_tanMap hs he]

/-- The derivative of the map at the centre in the direction of a vector. -/
theorem d_mapOf_centre (𝒜 : Ambient J (emC X.L)) (h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u) (η : X.Srf.S → E2) {y : X.Srf.S} (hy : y ∉ (endSystem δ X.hB).pts) :
    X.Srf.d (mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀) y (η y) = cvT X.N (tanField (emC X.L) X.B.a X.B.u η y) := by
  have hy' : y ∉ X.B.punct := fun h1 => hy ((mem_pts_iff X.hB).2 (Or.inl h1))
  have h1 : mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀ =ᶠ[𝓝 y] fun z => cvT X.N (ambMap (emC X.L) X.B.a X.B.u z) := by
    filter_upwards [X.hB.finite_punct.isClosed.isOpen_compl.mem_nhds hy'] with z hz
    rw [X.h₀.1 z hz, cvT_apply]
    exact Prod.ext rfl ((crdN X.N).symm_apply_apply _).symm
  have h2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (Fin X.N → ℝ)) (ambMap (emC X.L) X.B.a X.B.u) y := (smooth_ambMap 𝒜 (h.smooth y hy).1 (h.smooth y hy).2).mdifferentiableAt (by simp)
  have h3 := ((cvT X.N : (ℝ × (Fin X.N → ℝ)) →L[ℝ] ℝ × RN X.N).hasFDerivAt.hasMFDerivAt.comp y h2.hasMFDerivAt).mfderiv
  exact (congrArg (fun T : E2 →L[ℝ] ℝ × RN X.N => T (η y)) (h1.mfderiv_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, ℝ × RN X.N)))).trans (congrArg (fun T : E2 →L[ℝ] ℝ × RN X.N => T (η y)) h3)

end Values

/-! ## 3. The relation for smooth directions -/

section Smooth

attribute [local instance] Perturbation.marksFintype

variable {X X' : ChartData δ} [IsEmpty (Fin X.B.top)] [IsEmpty (FloorNode X.B)] [IsEmpty (IfacePair X.B)] [IsEmpty (Fin X'.B.top)] [IsEmpty (FloorNode X'.B)] [IsEmpty (IfacePair X'.B)]
  {𝒜 : Ambient J (emC X.L)} {𝒜' : Ambient J (emC X'.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {h' : (endSystem δ X'.hB).IsSmoothCylMap J.Jtilde X'.B.a X'.B.u}

/-- The images of the punctures. -/
theorem mem_punct_isoAt (f : Building.Iso (bld X.hB) (bld X'.hB)) (x : X.Srf.S) : x ∈ X.B.punct ↔ f.φ.φ x ∈ X'.B.punct :=
  Set.ext_iff.1 (f.rel.punct.symm.trans (BuildingData.punct_pull (B := X'.B) (e := f.φ))) x

/-- The images of the special points. -/
theorem mem_special_isoAt (f : Building.Iso (bld X.hB) (bld X'.hB)) (x : X.Srf.S) : x ∈ X.B.special ↔ f.φ.φ x ∈ X'.B.special :=
  Set.ext_iff.1 (f.rel.special.symm.trans (BuildingData.special_pull (B := X'.B) (e := f.φ))) x

/-- **The end systems of isomorphic buildings** correspond to each other. -/
theorem compatOn_iso (f : Building.Iso (bld X.hB) (bld X'.hB)) : CompatOn f.φ (endSystem δ X.hB) (endSystem δ X'.hB) where
  Γ x := mem_punct_isoAt f x
  D x y := by
    have h1 : s(x, y) ∈ (NodedSurface.sigma X.Y).nodes ↔ s(f.φ.φ x, f.φ.φ y) ∈ (NodedSurface.sigma X'.Y).nodes := by
      have h2 : Sym2.map f.φ.φ '' (NodedSurface.sigma X.Y).nodes = (NodedSurface.sigma X'.Y).nodes := f.φ.nodes
      rw [← h2]
      exact ((Sym2.map.injective f.φ.φ.injective).mem_set_image (a := s(x, y))).symm
    refine and_congr h1 ?_
    simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq]
    exact and_congr (not_congr (mem_punct_isoAt f x)) (not_congr (mem_punct_isoAt f y))
  w m x _ := congrArg (δ.δ m).δ (f.orbit le_rfl (δ.δ 0).pos (δ.δ 0).lt x).symm

/-- **A vector `v` of the space of maps has the variables `w`** of the floor. -/
def IsVarOf (D₀ : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u) (v : X.Sp 0) (w : DomX X 𝒜 h) : Prop :=
  v.2 = w.1 ∧ ∀ y ∉ (endSystem δ X.hB).pts, derMap X.𝓕.𝔅 X.L X.v₀ y v.1.2.2 = cvT X.N (fullEv 0 (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) (le_refl 2) y w.2)

variable {Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X'.glued X'.center X'.center_mem)} (C : Perturbation.Change X X' X'.center_mem Φ₀) {D₀ : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u} {D₁ : PunctChoice (endSystem δ X'.hB) J X'.B.a X'.B.u}

/-- **The derivative of the transition in the variables of the floors**, along a curve which is differentiable on the level `1`. -/
theorem _root_.SFT.Perturbation.Change.related_of_curve (hT : X.B.top = 0) (hT' : X'.B.top = 0) (hN : (NodedSurface.sigma X.Y).nodalPts = ∅) (hN' : (NodedSurface.sigma X'.Y).nodalPts = ∅) (D : X.FormData) (D' : X'.FormData) {q : ℝ → X.Sp 1} {q' : X.Sp 1}
    (h0 : X.Sp.toBase 1 (q 0) = X.center) (hq : HasDerivAt q q' 0) (hm : ∀ᶠ t in 𝓝 (0 : ℝ), X.Sp.toBase 1 (q t) ∈ X.O) {w' : X'.Sp 0} (hf : HasDerivAt (fun t => C.f (X.Sp.toBase 1 (q t))) w' 0)
    {w₁ : DomX X 𝒜 h} {w₂ : DomX X' 𝒜' h'} (h1 : IsVarOf D₀ (X.Sp.toBase 1 q') w₁) (h2 : IsVarOf D₁ w' w₂) :
    IsRelatedAlong 𝒜 𝒜' (ChartData.isoAt Φ₀).φ h h' D₀ D₁ (le_refl 2) 0 X.B.special X.𝓕.domainVar X'.𝓕.domainVar X.floorLev w₁ w₂ 0 := by
  obtain ⟨r, η, k1, k2, k3, k4⟩ := C.exists_velocity hN hN' hT hT' D D' h0 hq hm hf
  rw [h1.1, h2.1] at k3
  refine ⟨fun _ => r, η, k1, k2, k3, fun y hy => (cvT X'.N).injective ?_⟩
  have hy' : y ∉ X.B.punct := fun h3 => hy ((mem_pts_iff X.hB).2 (Or.inl h3))
  have hu : X.B.u y = X'.B.u ((ChartData.isoAt Φ₀).φ.φ y) := ((ChartData.isoAt Φ₀).comm_u y hy').symm
  have e1 : derMap X.𝓕.𝔅 X.L X.v₀ y (X.Sp.toBase 1 q').1.2.2 + X.Srf.d (mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀) y (η y) =
      cvT X.N (fullEv 0 (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) (le_refl 2) y w₁.2 + tanField (emC X.L) X.B.a X.B.u η y) := by
    rw [map_add, h1.2 y hy, d_mapOf_centre 𝒜 h η hy]
  have e2 : (mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀ y).2 = X.L.emb (X.B.u y) := congrArg Prod.snd (X.h₀.1 y hy')
  have e3 : 𝒜.aP (emC X.L (X.B.u y)) (fullEv 0 (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) (le_refl 2) y w₁.2 + tanField (emC X.L) X.B.a X.B.u η y) = _ :=
    (map_add _ _ _).trans (congrArg₂ (· + ·) (aP_fullEv 𝒜 h (le_refl 2) 0 D₀ w₁.2 hy) (aP_d_ambMap 𝒜 ((h.smooth y hy).1.mdifferentiableAt (by simp)) ((h.smooth y hy).2.mdifferentiableAt (by simp)) _))
  have e4 := k4 y hy'
  rw [e1, e2, cvT_tanG 𝒜 𝒜' (ChartData.isoAt Φ₀).φ C.smooth_Θ C.Θ_emb hu e3 r, h2.2 _ fun h3 => hy (((compatOn_iso (ChartData.isoAt Φ₀)).pts y).2 h3)] at e4
  refine e4.trans (congrArg (fun z => cvT X'.N (tanG (ChartData.isoAt Φ₀).φ 𝒜 𝒜' X'.B.u y z)) ?_)
  rw [zero_smul, sub_zero, add_assoc]
  rfl

end Smooth

/-! ## 4. The relation for all directions -/

section All

attribute [local instance] Perturbation.marksFintype

theorem ChartData.finite_marked (X : ChartData δ) : (X.B.special ∪ X.P).Finite :=
  (((X.hB.finite_neg.union X.hB.finite_mark).union X.hB.finite_pos).union (NodedSurface.sigma X.Y).finite_nodalPts).union (X.pts_eq ▸ X.K.pts.finite_toSet)

/-- Holomorphic vector fields vanish on the image of a holomorphic embedding of a surface without such fields. -/
theorem holField_eq_zero_of_emb {X X' : NodalSurface 0} {k : AlmostComplexStructure E2 X.S} {k' : AlmostComplexStructure E2 X'.S} (f : HolEmb k' k)
    {Z : Set X.S} {Z' : Set X'.S} (hZ : MapsTo f.f Z' Z) (h : holFields k' Z' = ⊥) {ξ : X.S → E2} (hξ : ξ ∈ holFields k Z) (y : X'.S) : ξ (f.f y) = 0 := by
  obtain ⟨h1, h2⟩ := hξ
  have k1 : f.pullV ξ ∈ Gamma0 Z' := f.pullV_mem hZ h1
  have k2 : IsDbar k' (f.pullV ξ) (f.pullΩ (0 : Omega01 k)).val := f.isDbar_pull (A := (0 : Omega01 k)) h1.1 h2
  rw [map_zero] at k2
  have k3 : f.pullV ξ = 0 := (Submodule.eq_bot_iff _).1 h _ ⟨k1, k2⟩
  have k5 : tf f.f y (f.pullV ξ y) = ξ (f.f y) := f.tf_tg y (ξ (f.f y))
  exact k5.symm.trans ((congrArg (tf f.f y) (congrFun k3 y)).trans (map_zero _))

/-- Holomorphic vector fields on a disjoint union. -/
theorem holFields_sigma {I : Type} [Finite I] {Y : I → NodalSurface 0} {Z : Set (NodedSurface.sigma Y).S} {Z' : ∀ c, Set (Y c).S} (hZ : ∀ c, MapsTo (HolEmb.mkSigma Y c).f (Z' c) Z) (h : ∀ c, holFields (Y c).j (Z' c) = ⊥) : holFields (NodedSurface.sigma Y).j Z = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun _ hξ => funext fun x => haveI : Nonempty (NodedSurface.sigma Y).S := ⟨x⟩; holField_eq_zero_of_emb (X := (NodedSurface.sigma Y).conn) (X' := Y x.1) (HolEmb.mkSigma Y x.1) (hZ x.1) (h x.1) hξ x.2

theorem holFields_piece (X : ChartData δ) (c : X.I) : holFields (X.Y c).j (markedPieces X.B X.P c).Z = ⊥ := by
  have h1 : (markedPieces X.B X.P c).IsStable := isStable_markedPieces X.hB (X.pts_eq ▸ X.K.pts.finite_toSet) (disjoint_left.2 fun z hz h => (X.con z (Finset.mem_coe.1 (X.pts_eq.symm ▸ hz))).1 h) X.stable c
  exact (Submodule.eq_bot_iff _).2 fun ξ hξ => MarkedSurface.dbar_injective_of_stable h1 hξ.1 hξ.2

/-- **The surface of the building with its special points and the points of the chart** is stable; so it has no holomorphic vector fields. -/
theorem ChartData.holFields_marked (X : ChartData δ) : holFields X.Srf.j (X.B.special ∪ X.P) = ⊥ :=
  holFields_sigma (Z' := fun c => (markedPieces X.B X.P c).Z) (fun c x hx => (mem_marked_iff (B := X.B) (P := X.P) (x := (⟨c, x⟩ : (NodedSurface.sigma X.Y).S))).1 hx) (holFields_piece X)

/-- Without floor nodes and interfaces there are no nodal points. -/
theorem ChartData.nodalPts_eq_empty (X : ChartData δ) [IsEmpty (FloorNode X.B)] [IsEmpty (IfacePair X.B)] : (NodedSurface.sigma X.Y).nodalPts = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
  have h1 : ∀ y ∈ (NodedSurface.sigma X.Y).nodalPts, y ∉ X.B.punct := fun y hy hp => by
    rcases hp with (h | ⟨z', h⟩) | (h | ⟨z, h⟩)
    · exact special_notMem (Or.inr h) (mem_nodalPts_sigma.1 hy)
    · exact isEmptyElim (⟨(y, z'), h⟩ : IfacePair X.B)
    · exact special_notMem (Or.inl (Or.inl h)) (mem_nodalPts_sigma.1 hy)
    · exact isEmptyElim (⟨(z, y), h⟩ : IfacePair X.B)
  obtain ⟨p, hp, hxp⟩ := hx
  exact isEmptyElim (⟨p, hp, fun y hy => h1 y ⟨p, hp, hy⟩⟩ : FloorNode X.B)

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x x' : a.S.A.Obj} {hx : x ∈ a.S.A.X.PObj.smoothSet} {hx' : x' ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hx) (S' : CentreSetup a 𝔉 bp hx')

namespace CentreSetup

/-- The point of level `1` over the centre. -/
abbrev zc : S.T.i.X.Sp 1 := (S.T.centrePt S.T.mem hx).z

/-- The derivative of the parametrization, as a map to the space of maps. -/
abbrev Dgc : S.Src 0 →L[ℝ] S.T.i.X.Sp 0 := S.M.Dg

theorem toBase_zc : S.T.i.X.Sp.toBase 1 S.zc = S.T.i.X.center := (S.T.centrePt S.T.mem hx).toBase_z.trans S.centred

/-- The derivative of a transition at the centre. -/
abbrev dtr {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (S'.T.i.X.glued S'.T.i.X.center S'.T.i.X.center_mem)} (C : Perturbation.Change S.T.i.X S'.T.i.X S'.T.i.X.center_mem Φ₀) : S.T.i.X.Sp 0 →L[ℝ] S'.T.i.X.Sp 0 :=
  scDeriv (E := S.T.i.X.Sp) (F := S'.T.i.X.Sp) (C.O ∩ {p | ∀ m, 0 ≤ p.1.1 m}) C.f S.zc

/-- **The relation in smooth directions.** -/
theorem related_smooth {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (S'.T.i.X.glued S'.T.i.X.center S'.T.i.X.center_mem)} (C : Perturbation.Change S.T.i.X S'.T.i.X S'.T.i.X.center_mem Φ₀) {q : S.Src 0} (hq : q ∈ S.Src.smooth)
    {w₁ : DomX S.T.i.X S.𝒜 S.h} {w₂ : DomX S'.T.i.X S'.𝒜 S'.h} (h1 : IsVarOf S.D₀ (S.Dgc q) w₁) (h2 : IsVarOf S'.D₀ (S.dtr S' C (S.Dgc q)) w₂) :
    IsRelatedAlong S.𝒜 S'.𝒜 (ChartData.isoAt Φ₀).φ S.h S'.h S.D₀ S'.D₀ (le_refl 2) 0 S.T.i.X.B.special S.T.i.X.𝓕.domainVar S'.T.i.X.𝓕.domainVar S.T.i.X.floorLev w₁ w₂ 0 := by
  have hquad : ∀ p : S.Src 0, p ∈ kquad S.T.i.X S.𝒜 S.h := fun p m => isEmptyElim m
  have hW : IsOpen S.M.W := by
    obtain ⟨-, O, hO, e⟩ := S.M.relOpen
    rw [e, show O ∩ kquad S.T.i.X S.𝒜 S.h = O from inter_eq_left.2 fun p _ => hquad p]; exact hO
  have hs : S.Src.toBase 1 S.M.cen ∈ S.Src.smooth := by rw [S.M_cen]; exact kcen_mem_smooth
  obtain ⟨γ, γ', g1, g2, g3, g4⟩ := exists_curve (F := S.T.i.X.Sp) hW S.M.smooth_g S.M.cen_mem hs hq
  have h0 : S.T.i.X.Sp.toBase 1 (γ 0) = S.T.i.X.center := g2.trans (S.M.g_cen.trans S.centred)
  have hz : γ 0 = S.zc := S.T.i.X.Sp.toBase_injective 1 (h0.trans S.toBase_zc.symm)
  have hm : ∀ᶠ t in 𝓝 (0 : ℝ), S.T.i.X.Sp.toBase 1 (γ t) ∈ S.T.i.X.O := g1.mono fun t ht => by rw [ht.2]; exact (S.T.mem_chart_O.1 (S.M.maps_g ht.1)).choose
  have hO : C.O ∩ {p : S.T.i.X.Sp 0 | ∀ m, 0 ≤ p.1.1 m} = C.O := inter_eq_left.2 fun p _ m => isEmptyElim m
  have hzO : S.T.i.X.Sp.toBase 1 S.zc ∈ C.O := by rw [S.toBase_zc]; exact C.tr.mem
  have hf : HasDerivAt (fun t => C.f (S.T.i.X.Sp.toBase 1 (γ t))) (S.dtr S' C (S.Dgc q)) 0 := by
    have k1 := (C.tr.smooth.isSc1.isSc1With_scDeriv.hasFDerivWithinAt S.zc (by rw [ScBanach.mem_lvlSet, hO]; exact hzO)).hasFDerivAt (by
      change S.T.i.X.Sp.toBase 1 ⁻¹' _ ∈ _
      rw [hO]
      exact (C.tr.isOpen.preimage (S.T.i.X.Sp.toBase 1).continuous).mem_nhds hzO)
    have k2 := k1.comp_hasDerivAt_of_eq (0 : ℝ) g3 hz.symm
    refine (congrArg (fun z => HasDerivAt (fun t => C.f (S.T.i.X.Sp.toBase 1 (γ t))) (S.dtr S' C z) 0) g4).mp k2
  have h1' : IsVarOf S.D₀ (S.T.i.X.Sp.toBase 1 γ') w₁ := by rw [g4]; exact h1
  exact C.related_of_curve S.top_eq S'.top_eq S.T.i.X.nodalPts_eq_empty S'.T.i.X.nodalPts_eq_empty S.T.i.D.toFormData S'.T.i.D.toFormData h0 g3 hm hf h1' h2

/-- The variables of the floor of a vector `v` of the space of maps. -/
def var (N : S.Src 0 →L[ℝ] S.Src 0) : S.Src 0 →L[ℝ] DomX S.T.i.X S.𝒜 S.h := (S.T.i.X.lamOp S.𝒜 S.h) ∘L (ContinuousLinearMap.id ℝ _ + N)

theorem var_apply (N : S.Src 0 →L[ℝ] S.Src 0) (q : S.Src 0) : S.var N q = S.lam (q + N q) := rfl

/-- **The derivative of a transition in the variables of the floors**: if `A` is the derivative read in the parametrizations, then `Λ (P q)` and `Λ' (P' A q)` describe the same variation, for all `q`. -/
theorem related {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (S'.T.i.X.glued S'.T.i.X.center S'.T.i.X.center_mem)} (C : Perturbation.Change S.T.i.X S'.T.i.X S'.T.i.X.center_mem Φ₀) {A : S.Src 0 →L[ℝ] S'.Src 0} (hA : ∀ q, S'.Dgc (A q) = S.dtr S' C (S.Dgc q))
    {N : S.Src 0 →L[ℝ] S.Src 0} (h1 : ∀ q, IsVarOf S.D₀ (S.Dgc q) (S.var N q)) {N' : S'.Src 0 →L[ℝ] S'.Src 0} (h2 : ∀ q, IsVarOf S'.D₀ (S'.Dgc q) (S'.var N' q)) (q : S.Src 0) :
    IsRelatedAlong S.𝒜 S'.𝒜 (ChartData.isoAt Φ₀).φ S.h S'.h S.D₀ S'.D₀ (le_refl 2) 0 S.T.i.X.B.special S.T.i.X.𝓕.domainVar S'.T.i.X.𝓕.domainVar S.T.i.X.floorLev (S.var N q) (S'.var N' (A q)) 0 :=
  haveI : Nonempty S.T.i.X.Srf.S := ⟨(S.T.i.X.A.nonempty 0).choose⟩
  haveI : Nonempty S'.T.i.X.Srf.S := ⟨(S'.T.i.X.A.nonempty 0).choose⟩
  isRelatedAlong_of_dense S.T.i.X.finite_marked S.T.i.X.holFields_marked (S.var N) (S'.var N' ∘L A) (S.Src.dense_smooth 0) (fun q hq => S.related_smooth S' C hq (h1 q) (hA q ▸ h2 (A q))) q

/-- The unipotent isomorphism in the form of `IsVarOf`. -/
theorem exists_isVarOf : ∃ (N : S.Src 0 →L[ℝ] S.Src 0) (_ : ∀ q, N (N q) = 0), IsCompactOperator N ∧ ∀ q, IsVarOf S.D₀ (S.Dgc q) (S.var N q) := by
  obtain ⟨N, hN, hc, h1⟩ := S.exists_unip
  refine ⟨N, hN, hc, fun q => ?_⟩
  obtain ⟨w, e1, e2⟩ := h1 q
  have e3 : S.Dgc q = ((q.1.1, q.1.2.1, w), (S.lam (q + N q)).1) := e1
  rw [e3]
  exact ⟨rfl, e2⟩

end CentreSetup

end All

end SFT
