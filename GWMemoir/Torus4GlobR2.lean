import GWMemoir.Torus4GlobR1
import GWMemoir.Torus4GlobS2
import GWMemoir.TorusEvalMap

/-!
# The relabelling `13 | 24` of the smooth chart: `T4gSmRel 1`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (p. 7), §3.1 (p. 66)
and Definition 2.12 (p. 30), for the relabellings of `GWMemoir.Torus4GlobS2`.

For a diffeomorphism `M` of `S²` which does not depend on `κ`, the relabelling
`μ(κ, [ξ]) = (m(κ), [ξ ∘ M⁻¹])` of `Λ₀ × E₀ / Λ'` is a product: a diffeomorphism of `Λ₀` and the
map of `E₀ / Λ'` induced by the sc-isomorphism `ξ ↦ ξ ∘ M⁻¹` of `E₀` (`exists_secIsoComp` of
`GWMemoir.Torus4GlobR1`), which fixes the constant sections and so the lattice `Λ'`.

* `t4rI N`: the sc-isomorphism `ξ ↦ ξ ∘ N` of `E₀ = H^{3,δ₀}(S², E)`; `t4rI_eta`,
  `t4rI_symm_eta`, `t4rI_cst`, `t4rI_symm_cst`.
* `t4rBar`: the induced map of `E₀ / Λ'`; **`t4rBar_isScSmoothMap`** (descent, `torusP` is a local
  sc-diffeomorphism).
* `t4r_isScSmoothMap_of_contMDiff`: a smooth self-map of `Λ₀` is sc-smooth.
* **`t4gSmRel_of_diffeo`**: `T4gSmRel s` when `M_{s, κ}` does not depend on `κ` and `m_s` is a
  diffeomorphism of `Λ₀`; **`t4gSmRel_one`**: `T4gSmRel 1` (`z ↦ 1/z`, `κ ↦ 1/κ`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## 1. The sc-isomorphism `ξ ↦ ξ ∘ N` of `E₀` -/

section Iso

variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs)

local notation "E₀" => secSc As δs h0s hmonos

/-- **The sc-isomorphism `ξ ↦ ξ ∘ N` of `E₀ = H^{3,δ₀}(S², E)`** for a diffeomorphism `N` of
`S²` (`exists_secIsoComp`). -/
def t4rI (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) : ScIso (E₀) (E₀) :=
  (exists_secIsoComp (rfl : sphere3.nodes = ∅) sphere3_chartsOnto (fun _ => rfl) As δs h0s hmonos
    (sphere3_sectionsDense q' As δs h0s hmonos) N).choose

variable {As δs h0s hmonos}

lemma t4rI_rep (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) (x : (E₀) 0) :
    IsRep (torusEta x ∘ N) (t4rI As δs h0s hmonos N 0 x).1 :=
  (exists_secIsoComp (rfl : sphere3.nodes = ∅) sphere3_chartsOnto (fun _ => rfl) As δs h0s hmonos
    (sphere3_sectionsDense q' As δs h0s hmonos) N).choose_spec.1 _ x (torusEta_spec x).2.1

lemma t4rI_symm_rep (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) (x : (E₀) 0) :
    IsRep (torusEta x ∘ N.symm) ((t4rI As δs h0s hmonos N 0).symm x).1 :=
  (exists_secIsoComp (rfl : sphere3.nodes = ∅) sphere3_chartsOnto (fun _ => rfl) As δs h0s hmonos
    (sphere3_sectionsDense q' As δs h0s hmonos) N).choose_spec.2 _ x (torusEta_spec x).2.1

lemma t4r_isContSection_comp (f : S2 → S2) (hf : Continuous f) (x : (E₀) 0) :
    IsContSection (X := sphere3) (fun _ => q') (torusEta x ∘ f) :=
  isContSection_of_const (fun _ => rfl) ((torusEta_continuous x).comp hf)

/-- **`ξ_{I x} = ξ_x ∘ N`.** -/
lemma t4rI_eta (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) (x : (E₀) 0) :
    torusEta (t4rI As δs h0s hmonos N 0 x) = torusEta x ∘ N :=
  eq_of_isRep rfl (fun _ => rfl) (torusEta_spec _).1
    (t4r_isContSection_comp N N.continuous x) (torusEta_spec _).2.1 (t4rI_rep N x)

lemma t4rI_symm_eta (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) (x : (E₀) 0) :
    torusEta ((t4rI As δs h0s hmonos N 0).symm x) = torusEta x ∘ N.symm :=
  eq_of_isRep rfl (fun _ => rfl) (torusEta_spec _).1
    (t4r_isContSection_comp N.symm N.symm.continuous x) (torusEta_spec _).2.1 (t4rI_symm_rep N x)

/-- `ξ ↦ ξ ∘ N` fixes the constant sections. -/
lemma t4rI_cst (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) (l : E) :
    t4rI As δs h0s hmonos N 0 (cstSc0 δs h0s hmonos l) = cstSc0 δs h0s hmonos l := by
  have h1 := t4rI_rep N (cstSc0 (A := As) δs h0s hmonos l)
  have h2 : torusEta (cstSc0 (A := As) δs h0s hmonos l) = fun _ => l :=
    eq_of_isRep rfl (fun _ => rfl) (torusEta_spec _).1
      (isContSection_of_const (X := sphere3) (u := fun _ => q') (fun _ => rfl) continuous_const)
      (torusEta_spec _).2.1
      (isRep_constBlocks As l)
  rw [h2] at h1
  exact Subtype.ext (isRep_unique rfl h1 (isRep_constBlocks As l))

lemma t4rI_symm_cst (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) (l : E) :
    (t4rI As δs h0s hmonos N 0).symm (cstSc0 δs h0s hmonos l) = cstSc0 δs h0s hmonos l := by
  rw [ContinuousLinearEquiv.symm_apply_eq, t4rI_cst]

end Iso

/-! ## 2. The induced map of `E₀ / Λ'` -/

section Bar

variable (L : TorusLattice E)
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  {As : SectionAtlas (E := E) sphere3 (fun _ => q')} {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0}
  {hmonos : StrictMono δs}

local notation "E₀" => secSc As δs h0s hmonos

/-- An sc-isomorphism of `E₀` fixing the constant sections preserves `Λ'`. -/
lemma t4r_lat_le (I : ScIso (E₀) (E₀))
    (hI : ∀ l : E, I 0 (cstSc0 δs h0s hmonos l) = cstSc0 δs h0s hmonos l) :
    torusLat L As δs h0s hmonos ≤
      (torusLat L As δs h0s hmonos).comap (I 0).toLinearEquiv.toLinearMap.toAddMonoidHom := by
  rintro _ ⟨l, hl, rfl⟩
  exact AddSubgroup.mem_comap.2 ⟨l, hl, (hI l).symm⟩

/-- **The map `[ξ] ↦ [I ξ]` of `E₀ / Λ'`.** -/
def t4rBar (I : ScIso (E₀) (E₀))
    (hI : ∀ l : E, I 0 (cstSc0 δs h0s hmonos l) = cstSc0 δs h0s hmonos l)
    (z : ULift.{1} (TorusX L As δs h0s hmonos)) : ULift.{1} (TorusX L As δs h0s hmonos) :=
  ULift.up (QuotientAddGroup.map _ _ (I 0).toLinearEquiv.toLinearMap.toAddMonoidHom
    (t4r_lat_le L I hI) z.down)

lemma t4rBar_mk (I : ScIso (E₀) (E₀))
    (hI : ∀ l : E, I 0 (cstSc0 δs h0s hmonos l) = cstSc0 δs h0s hmonos l) (x : (E₀) 0) :
    t4rBar L I hI (ULift.up (QuotientAddGroup.mk x)) = ULift.up (QuotientAddGroup.mk (I 0 x)) :=
  rfl

/-- The quotient map `E₀ → E₀ / Λ'` is sc-smooth (a local sc-diffeomorphism). -/
theorem t4r_isScSmoothMap_torusP :
    (torusEPoly As δs h0s hmonos).IsScSmoothMap (torusPoly L As δs h0s hmonos)
      (torusP L As δs h0s hmonos) := by
  refine MPolyfold.IsScSmoothOn.of_locally isOpen_univ fun a _ => ?_
  obtain ⟨U, V, inv, ha, hdf⟩ :=
    MPolyfold.isLocalScDiffeo_descend (torusP_isDescentMap L As δs h0s hmonos) a
  exact ⟨U, hdf.isScSmoothOn.isOpen, ha, subset_univ _, hdf.isScSmoothOn⟩

/-- **The induced map of `E₀ / Λ'` is sc-smooth.** -/
theorem t4rBar_isScSmoothMap (I : ScIso (E₀) (E₀))
    (hI : ∀ l : E, I 0 (cstSc0 δs h0s hmonos l) = cstSc0 δs h0s hmonos l) :
    (torusPoly L As δs h0s hmonos).IsScSmoothMap (torusPoly L As δs h0s hmonos)
      (t4rBar L I hI) := by
  refine MPolyfold.isScSmoothMap_descend_of_comp (torusP_isDescentMap L As δs h0s hmonos) ?_
  have hlift : (torusEPoly As δs h0s hmonos).IsScSmoothMap (torusEPoly As δs h0s hmonos)
      (fun a => ULift.up ⟨I 0 a.down.1, trivial⟩) :=
    saC_isScSmoothOn_retract _ _ _ _ isOpen_univ (isScDomain_univ _)
      (I.toScOperator.isScSmooth (isScDomain_univ _)) (fun _ _ => trivial) fun _ _ => rfl
  exact (t4r_isScSmoothMap_torusP L).comp hlift

lemma t4rBar_symm (I : ScIso (E₀) (E₀))
    (hI : ∀ l : E, I 0 (cstSc0 δs h0s hmonos l) = cstSc0 δs h0s hmonos l)
    (hI' : ∀ l : E, I.symm 0 (cstSc0 δs h0s hmonos l) = cstSc0 δs h0s hmonos l)
    (z : ULift.{1} (TorusX L As δs h0s hmonos)) : t4rBar L I.symm hI' (t4rBar L I hI z) = z := by
  obtain ⟨z⟩ := z
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  change ULift.up (QuotientAddGroup.mk ((I 0).symm (I 0 x))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

lemma t4rBar_symm' (I : ScIso (E₀) (E₀))
    (hI : ∀ l : E, I 0 (cstSc0 δs h0s hmonos l) = cstSc0 δs h0s hmonos l)
    (hI' : ∀ l : E, I.symm 0 (cstSc0 δs h0s hmonos l) = cstSc0 δs h0s hmonos l)
    (z : ULift.{1} (TorusX L As δs h0s hmonos)) : t4rBar L I hI (t4rBar L I.symm hI' z) = z := by
  obtain ⟨z⟩ := z
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  change ULift.up (QuotientAddGroup.mk (I 0 ((I 0).symm x))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]

end Bar

/-! ## 3. Smooth maps of `Λ₀` -/

section Lam

variable {Λ₀ : TopologicalSpace.Opens ℂ}

/-- **A smooth self-map of `Λ₀` is sc-smooth** for the constant sc-structure. -/
theorem t4r_isScSmoothMap_of_contMDiff {f : Λ₀ → Λ₀} (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f) :
    (torus4ΛPoly Λ₀).IsScSmoothMap (torus4ΛPoly Λ₀) f := by
  refine MPolyfold.IsScSmoothOn.of_exists_charts isOpen_univ hf.continuous.continuousOn
    fun x _ => ?_
  set e := chartAt ℂ x
  set e' := chartAt ℂ (f x)
  set φ := manifoldChart 𝓘(ℝ, ℂ) (Homeomorph.refl Λ₀) e
  set ψ := manifoldChart 𝓘(ℝ, ℂ) (Homeomorph.refl Λ₀) e'
  set V : Set Λ₀ := e.source ∩ f ⁻¹' e'.source
  have hVo : IsOpen V := e.open_source.inter (e'.open_source.preimage hf.continuous)
  have hVφ : V ⊆ φ.source := fun y hy => hy.1
  refine ⟨φ, ψ, V, isChart_manifoldChart_chartAt _ x, isChart_manifoldChart_chartAt _ (f x), hVo,
    ⟨mem_chart_source ℂ x, mem_chart_source ℂ (f x)⟩, fun y hy => ⟨trivial, hy.1⟩,
    fun y hy => hy.2, ?_⟩
  obtain ⟨W, hW, hWeq⟩ := φ.exists_isOpen_image_eq hVφ hVo
  have hS : IsOpen (φ '' V) := by
    rw [hWeq]
    exact (e.isOpen_extend_target (I := 𝓘(ℝ, ℂ))).inter hW
  have hc := (contMDiffOn_iff.1 (hf.contMDiffOn (s := univ))).2 x (f x)
  refine isScSmoothRetractMap_const_of_contDiffOn (V := ℂ) (V' := ℂ) hS (hc.mono ?_) ?_
  · rintro _ ⟨y, hy, rfl⟩
    refine ⟨(extChartAt 𝓘(ℝ, ℂ) x).map_source (by rw [extChartAt_source]; exact hy.1), ?_⟩
    change (extChartAt 𝓘(ℝ, ℂ) x).symm (extChartAt 𝓘(ℝ, ℂ) x y) ∈
      univ ∩ f ⁻¹' (extChartAt 𝓘(ℝ, ℂ) (f x)).source
    rw [(extChartAt 𝓘(ℝ, ℂ) x).left_inv (by rw [extChartAt_source]; exact hy.1),
      extChartAt_source]
    exact ⟨trivial, hy.2⟩
  · rintro _ ⟨y, hy, rfl⟩
    change ψ (f (φ.symm (φ y))) ∈ ψ.model.O
    rw [φ.symm_apply_apply (hVφ hy)]
    exact ψ.mapsTo_model _ hy.2

/-- A map of `Λ₀` induced by a map of `ℂ` smooth at the points of `Λ₀` is smooth. -/
theorem t4r_contMDiff_restrict {g : ℂ → ℂ} (hg : ∀ κ ∈ Λ₀, ContDiffAt ℝ ∞ g κ)
    (hmem : ∀ κ ∈ Λ₀, g κ ∈ Λ₀) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun κ : Λ₀ => (⟨g κ, hmem κ κ.2⟩ : Λ₀)) := by
  intro κ
  rw [← contMDiffWithinAt_univ, ← ContMDiffWithinAt.subtypeVal_comp_iff, contMDiffWithinAt_univ]
  change ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun κ : Λ₀ => g κ) κ
  rw [contMDiffAt_subtype_iff]
  exact (hg κ κ.2).contMDiffAt

end Lam

/-! ## 4. `T4gSmRel` for a relabelling which does not depend on `κ` -/

section Rel

variable (L : TorusLattice E)
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs)

local notation "TO" => Torus4O torus4ΛStd L As δs h0s hmonos
local notation "TP" => torus4Poly torus4ΛStd L As δs h0s hmonos

/-- **Products of sc-diffeomorphisms of `Λ₀` and of `E₀ / Λ'`** are sc-diffeomorphisms of
`Λ₀ × E₀ / Λ'`. -/
theorem t4r_isScDiffeoOn_prod {m m' : torus4ΛStd → torus4ΛStd}
    {b b' : ULift.{1} (TorusX L As δs h0s hmonos) → ULift.{1} (TorusX L As δs h0s hmonos)}
    (hm : (torus4ΛPoly torus4ΛStd).IsScSmoothMap (torus4ΛPoly torus4ΛStd) m)
    (hm' : (torus4ΛPoly torus4ΛStd).IsScSmoothMap (torus4ΛPoly torus4ΛStd) m')
    (hb : (torusPoly L As δs h0s hmonos).IsScSmoothMap (torusPoly L As δs h0s hmonos) b)
    (hb' : (torusPoly L As δs h0s hmonos).IsScSmoothMap (torusPoly L As δs h0s hmonos) b')
    (h1 : ∀ κ, m' (m κ) = κ) (h2 : ∀ κ, m (m' κ) = κ) (h3 : ∀ z, b' (b z) = z)
    (h4 : ∀ z, b (b' z) = z) :
    (TP).IsScDiffeoOn (TP) (fun p : TO => (m p.1, b p.2)) (fun p : TO => (m' p.1, b' p.2))
      univ univ := by
  have hs : ∀ {f : torus4ΛStd → torus4ΛStd}
      {g : ULift.{1} (TorusX L As δs h0s hmonos) → ULift.{1} (TorusX L As δs h0s hmonos)},
      (torus4ΛPoly torus4ΛStd).IsScSmoothMap (torus4ΛPoly torus4ΛStd) f →
      (torusPoly L As δs h0s hmonos).IsScSmoothMap (torusPoly L As δs h0s hmonos) g →
      (TP).IsScSmoothMap (TP) (fun p : TO => (f p.1, g p.2)) := fun hf hg =>
    MPolyfold.IsScSmoothOn.prodMk
      (hf.comp (MPolyfold.isScSmoothMap_fst _ _))
      (hg.comp (MPolyfold.isScSmoothMap_snd _ _))
  exact ⟨hs hm hb, hs hm' hb', mapsTo_univ _ _, mapsTo_univ _ _,
    fun p _ => Prod.ext (h1 p.1) (h3 p.2), fun p _ => Prod.ext (h2 p.1) (h4 p.2)⟩

/-- **`T4gSmRel s` when the Möbius map does not depend on `κ`**: if `M_{s, κ} = M` for all `κ`
and `m_s` is a diffeomorphism of `Λ₀`, the relabelling is `(κ, [ξ]) ↦ (m_s κ, [ξ ∘ M⁻¹])`. -/
theorem t4gSmRel_of_diffeo (s : Fin 3) (M : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞)
    (hM : ∀ κ y, t4gMob s κ y = M y) {m' : torus4ΛStd → torus4ΛStd}
    (hm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (t4gMsΛ s)) (hm' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ m')
    (h1 : ∀ κ, m' (t4gMsΛ s κ) = κ) (h2 : ∀ κ, t4gMsΛ s (m' κ) = κ) :
    T4gSmRel L As δs h0s hmonos s := by
  set I := t4rI As δs h0s hmonos M.symm
  have hI : ∀ l : E, I 0 (cstSc0 δs h0s hmonos l) = cstSc0 δs h0s hmonos l :=
    t4rI_cst M.symm
  have hI' : ∀ l : E, I.symm 0 (cstSc0 δs h0s hmonos l) = cstSc0 δs h0s hmonos l :=
    t4rI_symm_cst M.symm
  refine ⟨fun p => (t4gMsΛ s p.1, t4rBar L I hI p.2), fun p => (m' p.1, t4rBar L I.symm hI' p.2),
    t4r_isScDiffeoOn_prod L As δs h0s hmonos (t4r_isScSmoothMap_of_contMDiff hm)
      (t4r_isScSmoothMap_of_contMDiff hm') (t4rBar_isScSmoothMap L I hI)
      (t4rBar_isScSmoothMap L I.symm hI') h1 h2 (t4rBar_symm L I hI hI')
      (t4rBar_symm' L I hI hI'), fun κ x => ⟨I 0 x, rfl, fun y => ?_⟩⟩
  rw [t4rI_eta, hM]
  change torusPi L (torusEta x (M.symm (M y))) = _
  rw [M.symm_apply_apply]

/-- **`T4gSmRel 1`**: the relabelling `13 | 24`, `(κ, [ξ]) ↦ (1/κ, [ξ ∘ M₁⁻¹])`, `M₁ : z ↦ 1/z`,
is an sc-diffeomorphism of `Λ₀ × E₀ / Λ'`. -/
theorem t4gSmRel_one : T4gSmRel L As δs h0s hmonos 1 := by
  have hm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (t4gMsΛ 1) :=
    t4r_contMDiff_restrict (Λ₀ := torus4ΛStd) (g := fun κ => κ⁻¹)
      (fun κ hκ => (contDiffAt_inv ℂ (torus4ΛStd_spec κ hκ).1).restrict_scalars ℝ)
      (fun κ hκ => t4gMs_mem 1 hκ)
  refine t4gSmRel_of_diffeo L As δs h0s hmonos 1 t4gMob1 (fun _ _ => rfl) hm hm
    (fun κ => Subtype.ext (inv_inv (κ : ℂ))) (fun κ => Subtype.ext (inv_inv (κ : ℂ)))

end Rel

end GWMemoir
