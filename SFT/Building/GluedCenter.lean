import SFT.Building.GluedFibre
import SFT.Building.MapSpaceExample
import SFT.Building.TargetRetraction
import SFT.Building.ConstraintsExample
import SFT.Building.MapRegular

/-!
# The fibre equivalence at the centre, and for the structures `j(v)`

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.1 and 11.2; blueprint for the stable buildings, 14.4 and 14.5.

* `BuildingData.IsBuilding.glue_center`: for `a = 0`, `r = 0` the glued data are a building, of the same class as `B`.
* **`isBuilding_glueBuilding_center`**: the glued data `Ψ(0, 0, v₀)` over the centre are a building on every level on which `B` is one.
* **`isBundleBase_tgt`**: the retraction `P` onto the maps with values in `ℝ × Q` is a base of the model of `ModelBundle.lean`.
* **`BuildingFamily.eventually_isGoodStructure`**: the structures `j(v)` of a family of domains satisfy the hypotheses of `fibreEquiv` for `v` near `0`.
* **`exists_fibre_ellipsoid`**: an example for all hypotheses of `fibreEquiv`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J}

private theorem floorIndex_zero' {m i : ℕ} (hi : i ≤ m) : floorIndex (0 : Fin m → ℝ) i = i := by
  induction i with
  | zero => exact floorIndex_zero _
  | succ i ih => exact (floorIndex_succ_of_eq (r := (0 : Fin m → ℝ)) (m := ⟨i, hi⟩) rfl).trans (by rw [ih (by omega)])

/-- **For `a = 0`, `r = 0` the glued data are a building**, if the maps are those of `B` off the punctures. -/
theorem BuildingData.IsBuilding.glue_center [T2Space Q] {κ : ℕ} {δ' : OrbitsStar H → ℝ} (hB : B.IsBuilding κ δ') (hκ : 3 ≤ κ) (hδ : ∀ o, 0 < δ' o) (𝒟 : MultiDisks Y) {a : MultiPar Y}
    {r : Fin B.top → ℝ} (h0 : a = 0) (hr : r = 0) (hk : ∀ c, (𝒟 c).AgreesOn (Y c).j) {a' : (𝒟.glued a hk).S → ℝ} {u' : (𝒟.glued a hk).S → Q}
    (ha' : ∀ p ∉ B.punct, a' (𝒟.proj a hk p) = B.a p) (hu' : ∀ p ∉ B.punct, u' (𝒟.proj a hk p) = B.u p) : (B.glue 𝒟 a r hk a' u').IsBuilding κ δ' := by
  subst h0 hr
  have hc : 𝒟.core 0 = univ := eq_univ_of_forall fun p x hx => absurd rfl hx
  have hd : 𝒟.dom 0 = univ := eq_univ_of_forall fun p => MultiDisks.core_subset_dom (hc ▸ mem_univ p)
  have hBs := hB.isShape
  have ha : B.Admissible (0 : MultiPar Y) (0 : Fin B.top → ℝ) := ⟨fun _ => le_rfl, fun z z' h m _ => by
    obtain ⟨c, x, rfl, rfl⟩ := mem_nodes_sigma.1 h.1
    rw [MultiPar.at_mk]
    exact ⟨fun _ => rfl, fun _ => rfl⟩⟩
  let e : (𝒟.glued 0 hk).Iso (NodedSurface.sigma Y) := (𝒟.gluedZeroIso hk).symm
  have he : ∀ p, e.φ (𝒟.proj 0 hk p) = p := fun p => (𝒟.gluedZeroIso hk).symm_φ_apply p
  have he' : ∀ ζ, 𝒟.proj 0 hk (e.φ ζ) = ζ := fun ζ => (𝒟.gluedZeroIso hk).φ_symm_apply ζ
  have himg : ∀ A : Set (NodedSurface.sigma Y).S, 𝒟.proj 0 hk '' A = e.φ ⁻¹' A := fun A => by
    ext ζ
    exact ⟨fun ⟨p, hp, h⟩ => (show e.φ ζ ∈ A by rw [← h, he p]; exact hp), fun h => ⟨_, h, he' ζ⟩⟩
  refine (hB.pull e hκ hδ).congr (fun o => (hδ o).le) ⟨himg _, himg _, himg _, funext fun ζ => ?_, funext fun ζ => funext fun ζ' => ?_, fun ζ hζ => ?_, 0, fun ζ hζ => ?_⟩
    (funext fun ζ => ?_) (floorIndex_zero' le_rfl)
  · obtain ⟨p, hp, rfl⟩ := MultiDisks.exists_rep hk ζ
    exact (hBs.glue_floor hk ha hp).trans ((floorIndex_zero' (hB.floor_le p)).trans (congrArg B.floor (he p).symm))
  · obtain ⟨p, hp, rfl⟩ := MultiDisks.exists_rep hk ζ
    obtain ⟨p', hp', rfl⟩ := MultiDisks.exists_rep hk ζ'
    have h1 : (B.pull e).angle (𝒟.proj 0 hk p) (𝒟.proj 0 hk p') = Prod.map (𝒟.D 0 hk p) (𝒟.D 0 hk p') '' B.angle p p' := by
      refine (e.angle_preimage _ _ _).trans ?_
      rw [he p, he p']
      rfl
    rw [h1]
    ext w
    constructor
    · rintro ⟨z, z', -, -, h2, h3, h4⟩
      have h5 : z = p := (he z).symm.trans ((congrArg e.φ h2).trans (he p))
      have h6 : z' = p' := (he z').symm.trans ((congrArg e.φ h3).trans (he p'))
      rw [h5, h6] at h4
      exact h4
    · rintro ⟨w, hw, rfl⟩
      have h2 : B.IsIface p p' := by
        by_contra h2
        rw [hBs.angle_empty p p' h2] at hw
        exact hw
      have h3 : (0 : MultiPar Y).at' p = 0 := by
        obtain ⟨c, x, rfl, -⟩ := mem_nodes_sigma.1 h2.1
        rw [MultiPar.at_mk]
        rfl
      exact ⟨p, p', h2, h3, rfl, rfl, w, hw, rfl⟩
  · rw [BuildingData.punct_pull] at hζ
    have h1 := hu' _ hζ
    rw [he'] at h1
    exact h1
  · rw [BuildingData.punct_pull] at hζ
    have h1 := ha' _ hζ
    rw [he'] at h1
    exact h1.trans (add_zero _).symm
  · obtain ⟨p, hp, rfl⟩ := MultiDisks.exists_rep hk ζ
    exact (hBs.glue_orbit hk (hc ▸ subset_univ _) hp).trans (congrArg B.orbit (he p).symm)

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {𝔅 : BuildingDisks B} {L : BaseLoops B N} {hB : B.IsBuilding 3 (δ.δ 0).δ}

theorem gluePar_center (v : (ZSp δ hB N) 0) : gluePar (((0 : Fin B.top → ℝ), (0 : FloorNode B → ℂ), v) : (GSp δ hB N) 0) = 0 := by
  have hx' : (((0 : Fin B.top → ℝ), (0 : FloorNode B → ℂ), v) : (GSp δ hB N) 0) ∈ glueDom hB := mem_glueDom_zero (a := 0) (fun e => by rw [Pi.zero_apply, norm_zero]; norm_num) v
  refine funext fun c => PlumbingPar.ext' fun y => ?_
  have h0 : ∀ q : Sym2 (NodedSurface.sigma Y).S, glPar (((0 : Fin B.top → ℝ), (0 : FloorNode B → ℂ), v) : (GSp δ hB N) 0) q = 0 := fun q => by
    by_cases h : ∃ z : IfacePair B, s(z.1.1, z.1.2) = q
    · obtain ⟨z, rfl⟩ := h
      exact (glPar_iface_eq_zero_iff hx' z).2 rfl
    · by_cases h' : q ∈ (NodedSurface.sigma Y).nodes ∧ ∀ y ∈ q, y ∉ B.punct
      · exact glPar_node _ ⟨q, h'⟩
      · rw [glPar, dif_neg h, dif_neg h']
  rw [gluePar_at hx' c y, h0, gluingConst_zero]
  rfl

include hβ in
/-- **The glued data over the centre `(0, 0, v₀)` are a building**, on every level on which `B` is one. -/
theorem isBuilding_glueBuilding_center [T2Space Q] {κ : ℕ} {δ' : OrbitsStar H → ℝ} (h : B.IsBuilding κ δ') (hκ : 3 ≤ κ) (hδ : ∀ o, 0 < δ' o) (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (Y c).j)
    {v : (ZSp δ hB N) 0} (hv : IsCenter 𝔅 L v) : (glueBuilding β 𝔅 L hk (((0 : Fin B.top → ℝ), (0 : FloorNode B → ℂ), v) : (GSp δ hB N) 0)).IsBuilding κ δ' := by
  have h1 : withAngles δ B 𝔅 hB v = B := by
    have h2 : angleOf δ 𝔅 hB v = B.angle := funext fun z => funext fun z' => hv.2 z z'
    unfold withAngles
    rw [h2]
  have key : ∀ D : BuildingData H (NodedSurface.sigma Y), ∀ e : D = B, ∀ r : Fin D.top → ℝ, r = 0 →
      (D.glue 𝔅.𝒟 (gluePar (((0 : Fin B.top → ℝ), (0 : FloorNode B → ℂ), v) : (GSp δ hB N) 0)) r hk (fun ζ => (glueMap β 𝔅 L hk _ ζ).1) (glueQ β 𝔅 L hk _)).IsBuilding κ δ' := by
    rintro D rfl r hr
    refine h.glue_center hκ hδ 𝔅.𝒟 (gluePar_center v) hr hk (fun p hp => ?_) fun p hp => ?_
    · rw [glueMap_zero hk hβ v hp, hv.1 p hp]
    · exact glueQ_eq hk (by rw [glueMap_zero hk hβ v hp, hv.1 p hp])
  exact key _ h1 _ rfl

/-! ## The retraction onto the maps into `ℝ × Q` -/

/-- **The retraction `P` onto the maps with values in `ℝ × Q` is a base of the model.** -/
theorem isBundleBase_tgt (R : TargetProj L) {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)) :
    IsBundleBase 𝔅 L hB β hk (tgtRet hβ 𝔅 R hB) (range L.emb) where
  sub := fun _ hx => tauDom_subset_hatDom 𝔅 L hB hβ (tgtRet_subset hx)
  value x hx hrx y hy hyk := by
    have h1 : x ∈ hatDom hB := tauDom_subset_hatDom 𝔅 L hB hβ (tgtRet_subset hx)
    refine glueAt_mem_of_tgt_eq hk hx hrx ?_ fun h => hy ((mem_pts_iff hB).2 (Or.inl h))
    rw [← below_eq_dom 𝔅 hB h1]
    by_contra hcon
    obtain ⟨i, h0, b, w, hw, hyw⟩ := Necks.of_notMem_below hcon
    have hlen := Necks.NeckGluing.len_pos (hatPar_mem h1)
    have hd : y ∈ (𝔅.necks hB).disc (i, b) := ⟨w, closedBall_subset_closedBall (Necks.exp_le_one (hlen i h0)) hw, hyw⟩
    obtain ⟨p, hp, rfl⟩ := (𝔅.necks hB).exists_polar hd (by
      rintro rfl
      exact hy ((𝔅.necks hB).mem _))
    have h2 := hyk i h0 b p hp rfl
    have h3 := ten_lt (hatPar_mem h1) h0
    exact hcon ((Necks.polar_mem_below h0 b hp hlen).2 (by linarith))

/-! ## The structures `j(v)` -/

theorem isGoodStructure_j : IsGoodStructure B fun c => (Y c).j where
  free _ _ := Eventually.of_forall fun _ => rfl
  inj y := shiftJ_injective_of_orient (X := Y y.1) (fun _ _ _ => rfl) y.2

namespace BuildingFamily

variable {P F : Set (NodedSurface.sigma Y).S} (𝓕 : BuildingFamily B P F)

/-- `j(v) = j` near the free punctures, for all `v ∈ V`. -/
theorem agrees_free (o : 𝓕.T.Par) {z : (NodedSurface.sigma Y).S} (hz : z ∈ B.neg ∪ B.pos) :
    ∀ᶠ y : (NodedSurface.sigma Y).S in 𝓝 z, (((𝓕.S.G y.1).𝔡.j (o y.1).1.2)).J y.2 = (Y y.1).j.J y.2 := by
  obtain ⟨h1, h2, -⟩ := 𝓕.𝔅.free_hol z hz
  have h3 := (𝓕.𝔅.free z hz).continuousAt h1
  rw [ContinuousAt, h2] at h3
  filter_upwards [(𝓕.𝔅.free z hz).open_source.mem_nhds h1, h3 (closedBall_mem_nhds 0 one_pos)] with y h4 h5
  exact 𝓕.free_agrees z hz y.1 y.2 ⟨_, h5, (𝓕.𝔅.free z hz).left_inv h4⟩ _ ((𝓕.S.G y.1).𝔡 |> fun _ => ((𝓕.T.F y.1).v_mem (o y.1)))

/-- **14.4: the structures `j(v)` satisfy the hypotheses** if they induce the orientation of `j`. -/
theorem isGoodStructure (o : 𝓕.T.Par) (h : ∀ c, PreservesOrientation (Y c) ((𝓕.S.G c).𝔡.j (o c).1.2)) : IsGoodStructure B fun c => (𝓕.S.G c).𝔡.j (o c).1.2 where
  free _ hz := 𝓕.agrees_free o hz
  inj y := shiftJ_injective_of_orient (X := Y y.1) (h y.1) y.2

/-- **They do so for `v` near `0`.** -/
theorem eventually_isGoodStructure : ∀ᶠ o in 𝓝 (0 : 𝓕.T.Par), IsGoodStructure B fun c => (𝓕.S.G c).𝔡.j (o c).1.2 := by
  have h1 : ∀ c, ∀ᶠ o in 𝓝 (0 : 𝓕.T.Par), PreservesOrientation (Y c) ((𝓕.S.G c).𝔡.j (o c).1.2) := fun c => by
    have h2 := eventually_preservesOrientation (X := Y c) ((𝓕.S.G c).𝔡.smooth 0 (𝓕.S.G c).𝔡.zero_mem) (𝓕.S.G c).𝔡.j_zero
    have h3 : Continuous fun o : 𝓕.T.Par => (o c).1.2 := continuous_snd.comp (continuous_subtype_val.comp (continuous_apply c))
    exact (h3.tendsto 0).eventually h2
  exact (eventually_all.2 h1).mono fun o ho => 𝓕.isGoodStructure o ho

/-- **`χ = Id` on the discs** at the nodal points and at the free punctures. -/
theorem shiftJ_of_agrees (o : 𝓕.T.Par) {y : (NodedSurface.sigma Y).S} (h : ((𝓕.S.G y.1).𝔡.j (o y.1).1.2).J y.2 = (Y y.1).j.J y.2) (v : E2) :
    shiftJ (NodedSurface.sigma Y).j (MultiDisks.withK fun c => (𝓕.S.G c).𝔡.j (o c).1.2).j y v = v :=
  shiftJ_eq_id (j := (Y y.1).j) (κ := (𝓕.S.G y.1).𝔡.j (o y.1).1.2) h v

end BuildingFamily

/-! ## An example -/

open Ellipsoid in
/-- **An example for all hypotheses of `fibreEquiv`**: a building of height two over the ellipsoid `S³` with an interface pair, its family of domains, the retraction `P` onto the maps into
`ℝ × Q`, and the centre `x = (0, 0, v₀)`, `P(x) = x`; the glued data over `x` are a building. -/
theorem exists_fibre_ellipsoid {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) :
    ∃ (δ : WeightSequence (ellCJ hb)) (I : Type) (_ : Finite I) (Y : I → NodalSurface 0) (B : BuildingData (ellSH hb) (NodedSurface.sigma Y))
      (hB : B.IsBuilding 3 (δ.δ 0).δ) (N : ℕ) (P F : Set (NodedSurface.sigma Y).S) (𝓕 : BuildingFamily B P F) (L : BaseLoops B N) (r : ScRetraction (GSp δ hB N) {x | ∀ m, 0 ≤ x.1 m})
      (Pr : RN N → Cx (RN N) →L[ℝ] Cx (RN N)) (x : (GSp δ hB N) 0) (hk : ∀ c, (𝓕.𝔅.𝒟 c).AgreesOn (Y c).j),
      B.top = 1 ∧ Nonempty (IfacePair B) ∧ IsBundleBase 𝓕.𝔅 L hB Neck.stdCutoff hk r (range L.emb) ∧ x ∈ r.U ∧ r x = x ∧ x ∈ hatDom hB ∧
        IsGoodStructure B (fun c => (Y c).j) ∧ (glueBuilding Neck.stdCutoff 𝓕.𝔅 L hk x).IsBuilding 3 (δ.δ 0).δ ∧ IsProperEmbedding R3 L.emb ∧ IsCxProj (ellCJ hb).Jtilde L.emb Pr := by
  obtain ⟨δ, α, z, z', -, -, htop, hi, -⟩ := exists_building_transversal hb hirr
  obtain ⟨I, hI, Y, e, hB, N, L, -, -, A, P, 𝓕, -, v₀, -, -, -, -, hv, -⟩ := α.exists_family δ
  obtain ⟨x, rfl⟩ := e.surjective z
  obtain ⟨x', rfl⟩ := e.surjective z'
  obtain ⟨R⟩ := nonempty_targetProj L
  obtain ⟨Pr, hPr⟩ := exists_isCxProj L.isProperEmbedding (ellCJ hb).toCylJ.smooth (ellCJ hb).toCylJ.sq
  have hk : ∀ c, (𝓕.𝔅.𝒟 c).AgreesOn (Y c).j := fun _ => SmallDiskStructure.agreesOn_j
  have hv' : v₀ ∈ tgtSet 𝓕.𝔅 L hB (range L.emb) := fun y hy => ⟨_, (congrArg Prod.snd (hv.1 y hy)).symm⟩
  obtain ⟨h1, h2⟩ := tgt_center (hβ := Neck.isCutoff_stdCutoff) (𝔅 := 𝓕.𝔅) (R := R) (hB := hB) hv'
  have h3 := isBundleBase_tgt (hB := hB) Neck.isCutoff_stdCutoff R hk
  exact ⟨δ, I, hI, Y, _, hB, N, P, _, 𝓕, L, _, Pr, _, hk, htop, ⟨⟨(x, x'), (α.data.isIface_pull e x x').2 hi⟩⟩, h3, h1, h2, h3.sub h1, isGoodStructure_j,
    isBuilding_glueBuilding_center Neck.isCutoff_stdCutoff hB le_rfl (δ.δ 0).pos hk hv, L.isProperEmbedding, hPr⟩

end SFT
