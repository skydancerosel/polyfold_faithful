import GWMemoir.General.UniversalFamilies

/-!
# The topology of the Deligne–Mumford space: neighbourhoods of a class

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, Proposition 2.4 (p. 15).

## Main results

* **`eventually_sameOrientation`**: the structures which give the same orientation as `j` contain a
  `C^∞`-neighbourhood of `j`.
* **`exists_basicSet_subset`**: every neighbourhood of `[α]` contains a set `V(α, U, D, ε)`, for
  every
  small disk structure `D` off the marked points and for both gluing profiles; from Theorems 2.13
  and 2.19.
* `basicSet_exponential`: `V(α, U, D, ε)` for the exponential profile is `V(α, U, D, ε')` for the
  logarithmic profile, `ε' = e^{-2πφ(ε)}`.
* **`isTopologicalBasis_dmBasis`**: Proposition 2.4: the sets `V(α, U, D, ε)` are a basis of the
  DM-topology.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir.General

open SmallDiskStructure LocalFamily Neck

/-! ## 1. Structures giving the same orientation -/

section Orientation

/-- If `T² = T'² = -1` and `T' - T` is small, then `T'v = a v + b Tv` with `b > 0`. -/
lemma exists_pos_of_close {T T' : E2 →L[ℝ] E2} {C : ℝ} (hC : 1 ≤ C) (hT : ‖T‖ ≤ C)
    (h1 : ∀ v, T (T v) = -v) (hd : ‖T' - T‖ * C < 1 / 4) {v : E2} (hv : v ≠ 0) :
    ∃ a b : ℝ, 0 < b ∧ T' v = a • v + b • T v := by
  have hli : LinearIndependent ℝ ![v, T v] := by
    refine LinearIndependent.pair_iff.2 fun s t hst => ?_
    have h2 := congrArg T hst
    rw [map_add, map_smul, map_smul, h1, map_zero] at h2
    have h3 : (s ^ 2 + t ^ 2) • v = 0 := by
      have : (s ^ 2 + t ^ 2) • v = s • (s • v + t • T v) - t • (s • T v + t • -v) := by module
      rw [this, hst, h2, smul_zero, smul_zero, sub_zero]
    have h4 := (smul_eq_zero.1 h3).resolve_right hv
    constructor <;> nlinarith [sq_nonneg s, sq_nonneg t]
  have hspan : T' v ∈ Submodule.span ℝ (range ![v, T v]) := by
    have h5 := hli.span_eq_top_of_card_eq_finrank (by simp [E2])
    rw [h5]; trivial
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty, singleton_union,
    Submodule.mem_span_pair] at hspan
  obtain ⟨a, b, hab⟩ := hspan
  refine ⟨a, b, ?_, hab.symm⟩
  by_contra hb
  push Not at hb
  set w := (T' - T) v with hw
  have hw1 : w = a • v + (b - 1) • T v := by
    rw [hw, sub_apply, ← hab]; module
  have hw2 : (a ^ 2 + (b - 1) ^ 2) • v = a • w - (b - 1) • T w := by
    rw [hw1, map_add, map_smul, map_smul, h1]; module
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hw3 : ‖w‖ ≤ ‖T' - T‖ * ‖v‖ := (T' - T).le_opNorm v
  have hTw : ‖T w‖ ≤ C * ‖w‖ := (T.le_opNorm w).trans (by gcongr)
  have h6 : (a ^ 2 + (b - 1) ^ 2) * ‖v‖ ≤ (|a| + |b - 1|) * (C * ‖w‖) := by
    calc (a ^ 2 + (b - 1) ^ 2) * ‖v‖ = ‖(a ^ 2 + (b - 1) ^ 2) • v‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      _ ≤ ‖a • w‖ + ‖(b - 1) • T w‖ := by rw [hw2]; exact norm_sub_le _ _
      _ = |a| * ‖w‖ + |b - 1| * ‖T w‖ := by rw [norm_smul, norm_smul]; rfl
      _ ≤ |a| * (C * ‖w‖) + |b - 1| * (C * ‖w‖) := by
          gcongr
          exact le_mul_of_one_le_left (norm_nonneg _) hC
      _ = _ := by ring
  have h7 : C * ‖w‖ ≤ 1 / 4 * ‖v‖ := by
    calc C * ‖w‖ ≤ C * (‖T' - T‖ * ‖v‖) := by gcongr
      _ = (‖T' - T‖ * C) * ‖v‖ := by ring
      _ ≤ _ := by gcongr
  have h8 : a ^ 2 + (b - 1) ^ 2 ≤ (|a| + |b - 1|) * (1 / 4) := by
    refine le_of_mul_le_mul_right ?_ hv0
    calc _ ≤ _ := h6
      _ ≤ (|a| + |b - 1|) * (1 / 4 * ‖v‖) := by gcongr
      _ = _ := by ring
  have h9 : 1 ≤ |b - 1| := by rw [abs_of_nonpos (by linarith)]; linarith
  have h10 : (b - 1) ^ 2 = |b - 1| ^ 2 := (sq_abs _).symm
  have h11 : a ^ 2 = |a| ^ 2 := (sq_abs _).symm
  rw [h10, h11] at h8
  nlinarith [sq_nonneg (|a| - 1 / 8)]

variable {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M]

/-- **The structures giving the same orientation as `j` contain a `C^∞`-neighbourhood of `j`.** -/
theorem eventually_sameOrientation [CompactSpace M] (j : AlmostComplexStructure E2 M) :
    ∀ᶠ k in 𝓝 j, SameOrientation k j := by
  -- near one point
  have hloc : ∀ x₀ : M, ∃ N ∈ 𝓝 x₀, ∀ᶠ k in 𝓝 j, ∀ x ∈ N, ∀ v, v ≠ 0 →
      ∃ a b : ℝ, 0 < b ∧ k.J x v = a • v + b • j.J x v := by
    intro x₀
    set φ := extChartAt 𝓘(ℝ, E2) x₀ with hφ
    have ht : φ.target ∈ 𝓝 (φ x₀) := extChartAt_target_mem_nhds x₀
    obtain ⟨K, hK1, hK2, hK3⟩ := local_compact_nhds ht
    have hsm : ContinuousOn (readJField j x₀) K := fun y hy => by
      have h1 := (SmoothFamilyAt.contDiffAt_readField (W := ℝ) (w₀ := 0)
        (smoothFamilyAt_const (A := j.J) j.smooth 0) (hK2 hy)).continuousAt
      exact (ContinuousAt.comp (f := fun y : E2 => ((0 : ℝ), y)) (x := y) h1
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    obtain ⟨C₀, hC₀⟩ := hK3.exists_bound_of_continuousOn hsm
    set C := max C₀ 1 with hC
    have hCpos : 0 < C := lt_of_lt_of_le one_pos (le_max_right _ _)
    have h2 := (continuousAt_acs_iff (j := fun k => k) (t₀ := j)).1 continuousAt_id x₀ 0 K hK3 hK2
    rw [Metric.tendstoUniformlyOn_iff] at h2
    have h3 := h2 (1 / (4 * C)) (by positivity)
    refine ⟨φ.source ∩ φ ⁻¹' K, inter_mem (extChartAt_source_mem_nhds x₀)
      ((continuousAt_extChartAt x₀).preimage_mem_nhds hK1), ?_⟩
    filter_upwards [h3] with k hk x hx v hv
    have hy : φ x ∈ φ.target := φ.map_source hx.1
    let A : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ x
    let B : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ.symm (φ x)
    have hBA : ∀ u, B (A u) = u := fun u => by
      have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓘(ℝ, E2)) hx.1
      rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at h
      exact congrArg (fun T : E2 →L[ℝ] E2 => T u) h
    have hread : ∀ i : AlmostComplexStructure E2 M, ∀ u,
        readJField i x₀ (φ x) u = A (i.J x (B u)) := fun i u => by
      have e : φ.symm (φ x) = x := φ.left_inv hx.1
      change (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ (φ.symm (φ x)) : E2 →L[ℝ] E2)
        (i.J (φ.symm (φ x)) (B u)) = _
      rw [e]; rfl
    have hAB : ∀ u, A (B u) = u := by
      have hinj : Injective A := fun u u' h => by rw [← hBA u, h, hBA]
      have hsur : Surjective A := LinearMap.surjective_of_injective (f := A.toLinearMap) hinj
      intro u
      obtain ⟨u', rfl⟩ := hsur u
      rw [hBA]
    have hsq : ∀ u, readJField j x₀ (φ x) (readJField j x₀ (φ x) u) = -u := fun u => by
      rw [hread, hread, hBA, J_J, map_neg, hAB]
    have hAv : A v ≠ 0 := fun h => hv (by rw [← hBA v, h, map_zero])
    have hdist : ‖readJField k x₀ (φ x) - readJField j x₀ (φ x)‖ < 1 / (4 * C) := by
      have h4 := hk (φ x) hx.2
      rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp, comp_apply, comp_apply,
        LinearIsometryEquiv.dist_map, dist_comm, dist_eq_norm] at h4
      exact h4
    obtain ⟨a, b, hb, hab⟩ := exists_pos_of_close (T := readJField j x₀ (φ x))
      (T' := readJField k x₀ (φ x)) (le_max_right C₀ 1)
      ((hC₀ _ hx.2).trans (le_max_left _ _)) hsq
      (by calc _ < 1 / (4 * C) * C := by gcongr
            _ = 1 / 4 := by field_simp) hAv
    refine ⟨a, b, hb, ?_⟩
    rw [hread, hread, hBA] at hab
    have h5 := congrArg B hab
    rwa [map_add, map_smul, map_smul, hBA, hBA, hBA] at h5
  choose N hN hN' using hloc
  obtain ⟨F, hF⟩ := finite_cover_nhds hN
  have h6 : ∀ᶠ k in 𝓝 j, ∀ x₀ ∈ F, ∀ x ∈ N x₀, ∀ v, v ≠ 0 →
      ∃ a b : ℝ, 0 < b ∧ k.J x v = a • v + b • j.J x v :=
    (eventually_all_finset F).2 fun x₀ _ => hN' x₀
  filter_upwards [h6] with k hk x v hv
  obtain ⟨x₀, hx₀, hx⟩ := mem_iUnion₂.1 (hF ▸ mem_univ x : x ∈ ⋃ x₀ ∈ F, N x₀)
  exact hk x₀ hx₀ x hx v hv

end Orientation

/-! ## 2. The neighbourhoods of a class -/

variable {L : Type} {κ : GluingProfile} {α : MarkedSurface L}

/-- The parameter `(a, k, M)`. -/
def basePar (α : MarkedSurface L) (𝒟 : SmallDiskStructure α.X) (a : GluingPar α.X)
    (k : {k : AlmostComplexStructure E2 α.X.S // 𝒟.AgreesOn k}) : DomainPar 𝒟 α.marks :=
  (a, k, Subtype.val)

lemma continuous_basePar (α : MarkedSurface L) (𝒟 : SmallDiskStructure α.X) :
    Continuous fun z : GluingPar α.X × {k : AlmostComplexStructure E2 α.X.S // 𝒟.AgreesOn k} =>
      basePar α 𝒟 z.1 z.2 :=
  continuous_fst.prodMk (continuous_snd.prodMk continuous_const)

/-- The surface of the parameter `(a, k, M)` is `(S_a, k_a, M_a, D_a)`. -/
def baseParIso (hα : α.Admissible) (𝒟 : SmallDiskStructure α.X) (a : GluingPar α.X)
    (k : {k : AlmostComplexStructure E2 α.X.S // 𝒟.AgreesOn k}) :
    MarkedSurface.Iso (domSurf κ (markLabel α) (basePar α 𝒟 a k))
      (α.glue 𝒟 (κ.par a) k.1 k.2) :=
  ⟨NodalSurface.Iso.refl _, fun l => by
    change (fun ζ => ζ) '' (𝒟.proj (κ.par a) '' (Subtype.val '' {i | markLabel α i = l})) =
      𝒟.proj (κ.par a) '' α.P l
    rw [image_markLabel hα, image_id']⟩

lemma goodPoints_basePar (hα : α.Admissible) {𝒟 : SmallDiskStructure α.X}
    (hoff : Disjoint 𝒟.union α.marks) (a : GluingPar α.X)
    (k : {k : AlmostComplexStructure E2 α.X.S // 𝒟.AgreesOn k}) :
    GoodPoints κ (basePar α 𝒟 a k) where
  mem_dom i := MarkedSurface.marks_subset_dom hoff i.2
  not_nodal i := disjoint_left.1 hα.off_nodes i.2
  injective := fun i i' h => Subtype.ext (MarkedSurface.injOn_marks hoff i.2 i'.2 h)

/-- **The glued surfaces near `α`.**  The surfaces `(S_a, k_a, M_a, D_a)`, `(a, k)` near `(0, j)`,
are isomorphic to members `α_{μ(a, k)}` of the uniformizing family, `μ` continuous. -/
theorem exists_continuous_classifying {F : LocalFamily α} (h : IsUniformizing κ F)
    (hu : UniversalProperty κ F) (𝒟 : SmallDiskStructure α.X) (hoff : Disjoint 𝒟.union α.marks) :
    ∃ μ : GluingPar α.X × {k : AlmostComplexStructure E2 α.X.S // 𝒟.AgreesOn k} → F.O,
      μ (0, ⟨α.X.j, fun _ _ _ => rfl⟩) = 0 ∧
      ContinuousAt μ (0, ⟨α.X.j, fun _ _ _ => rfl⟩) ∧
      ∀ᶠ z in 𝓝 ((0 : GluingPar α.X), (⟨α.X.j, fun _ _ _ => rfl⟩ :
        {k : AlmostComplexStructure E2 α.X.S // 𝒟.AgreesOn k})),
        Nonempty (MarkedSurface.Iso (α.glue 𝒟 (κ.par z.1) z.2.1 z.2.2) (F.surf κ (μ z))) := by
  have : Finite α.marks := h.adm.finite
  set k₀ : {k : AlmostComplexStructure E2 α.X.S // 𝒟.AgreesOn k} := ⟨α.X.j, fun _ _ _ => rfl⟩
  have e0 : MarkedSurface.Iso (α.glue 𝒟 (κ.par 0) k₀.1 k₀.2) α := by
    rw [κ.par_zero]; exact (α.glueZero 𝒟 k₀.1 k₀.2).symm
  obtain ⟨μ, f, h1, -, h3⟩ := hu α.X 𝒟 α.marks (markLabel α) (basePar α 𝒟 0 k₀)
    (goodPoints_basePar h.adm hoff 0 k₀) 0
    (((baseParIso h.adm 𝒟 0 k₀).trans e0).trans (F.isoZero κ))
  have hc : ContinuousAt (fun z : GluingPar α.X ×
      {k : AlmostComplexStructure E2 α.X.S // 𝒟.AgreesOn k} => basePar α 𝒟 z.1 z.2) (0, k₀) :=
    (continuous_basePar α 𝒟).continuousAt
  refine ⟨fun z => μ (basePar α 𝒟 z.1 z.2), h1,
    ContinuousAt.comp (g := μ) h3.self_of_nhds.continuousAt hc, ?_⟩
  filter_upwards [hc.eventually h3] with z hz
  obtain ⟨φ, -⟩ := hz.iso
  exact ⟨(baseParIso h.adm 𝒟 z.1 z.2).symm.trans φ⟩

/-- A neighbourhood of `(0, j)` contains the parameters with `|a| < ε`, `k ∈ U`. -/
lemma exists_box {𝒟 : SmallDiskStructure α.X}
    {P : GluingPar α.X × {k : AlmostComplexStructure E2 α.X.S // 𝒟.AgreesOn k} → Prop}
    (hP : ∀ᶠ z in 𝓝 ((0 : GluingPar α.X), (⟨α.X.j, fun _ _ _ => rfl⟩ :
        {k : AlmostComplexStructure E2 α.X.S // 𝒟.AgreesOn k})), P z) :
    ∃ (U : Set (AlmostComplexStructure E2 α.X.S)) (ε : ℝ), IsOpen U ∧ α.X.j ∈ U ∧
      (∀ k ∈ U, SameOrientation k α.X.j) ∧ 0 < ε ∧ ε < 1 / 2 ∧
      ∀ (a : GluingPar α.X) (k : AlmostComplexStructure E2 α.X.S) (hk : 𝒟.AgreesOn k),
        (∀ p, ‖a.1 p‖ < ε) → k ∈ U → P (a, ⟨k, hk⟩) := by
  rw [nhds_prod_eq, eventually_prod_iff] at hP
  obtain ⟨pa, ha, pb, hb, hab⟩ := hP
  have ha' : ∀ᶠ a : GluingPar α.X in comap Subtype.val (𝓝 (0 : α.X.nodes → ℂ)), pa a := by
    have : 𝓝 (0 : GluingPar α.X) = comap Subtype.val (𝓝 (0 : α.X.nodes → ℂ)) :=
      nhds_subtype_eq_comap
    rwa [this] at ha
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff.1 (eventually_comap.1 ha')
  have hb' : ∀ᶠ y : {k : AlmostComplexStructure E2 α.X.S // 𝒟.AgreesOn k} in
      comap Subtype.val (𝓝 α.X.j), pb y := by
    have : 𝓝 (⟨α.X.j, fun _ _ _ => rfl⟩ : {k : AlmostComplexStructure E2 α.X.S //
      𝒟.AgreesOn k}) = comap Subtype.val (𝓝 α.X.j) := nhds_subtype_eq_comap
    rwa [this] at hb
  obtain ⟨U, hU, hUo, hUj⟩ := eventually_nhds_iff.1
    ((eventually_comap.1 hb').and (eventually_sameOrientation α.X.j))
  refine ⟨U, min ε (1 / 4), hUo, hUj, fun k hk => (hU k hk).2, by positivity,
    (min_le_right _ _).trans_lt (by norm_num), fun a k hk h2 h3 => ?_⟩
  refine hab (h1 (y := a.1) ?_ a rfl) ((hU k h3).1 ⟨k, hk⟩ rfl)
  rw [dist_zero_right]
  exact (pi_norm_lt_iff hε).2 fun p => (h2 p).trans_le (min_le_left _ _)

/-- **Every neighbourhood of `[α]` contains a set `V(α, U, D, ε)`**, for each of the gluing profiles
and every small disk structure `D` off the marked points; moreover all the surfaces
`(S_a, k_a, M_a, D_a)`, `|a| < ε`, `k ∈ U`, are stable. -/
theorem exists_basicSet_subset {F : LocalFamily α} (h : IsUniformizing κ F)
    (hu : UniversalProperty κ F) (𝒟 : SmallDiskStructure α.X) (hoff : Disjoint 𝒟.union α.marks)
    {W : Set (Moduli L)} (hW : IsOpen W) (hα : Moduli.mk α h.adm h.stable_center ∈ W) :
    ∃ (U : Set (AlmostComplexStructure E2 α.X.S)) (ε : ℝ), IsOpen U ∧ α.X.j ∈ U ∧
      (∀ k ∈ U, SameOrientation k α.X.j) ∧ 0 < ε ∧ ε < 1 / 2 ∧ basicSet κ α 𝒟 U ε ⊆ W ∧
      ∀ (a : GluingPar α.X) (k : AlmostComplexStructure E2 α.X.S) (hk : 𝒟.AgreesOn k),
        (∀ p, ‖a.1 p‖ < ε) → k ∈ U → (α.glue 𝒟 (κ.par a) k hk).IsStable := by
  obtain ⟨μ, h1, h2, h3⟩ := exists_continuous_classifying h hu 𝒟 hoff
  have h4 : ContinuousAt (fun z => F.cls κ h.adm h.stable (μ z)) (0, ⟨α.X.j, fun _ _ _ => rfl⟩) :=
    ContinuousAt.comp (g := F.cls κ h.adm h.stable) h.continuous.continuousAt h2
  have h5 := h4.eventually (hW.mem_nhds (by
    change F.cls κ h.adm h.stable (μ _) ∈ W
    rw [h1, h.cls_zero]; exact hα))
  obtain ⟨U, ε, a1, a2, a3, a4, a5, a6⟩ := exists_box (h3.and h5)
  refine ⟨U, ε, a1, a2, a3, a4, a5, ?_, fun a k hk b1 b2 => ?_⟩
  · rintro q ⟨a, k, hk, c1, c2, c3, c4, rfl⟩
    obtain ⟨⟨φ⟩, d⟩ := a6 a k hk c3 c4
    have e : Moduli.mk _ c1 c2 = F.cls κ h.adm h.stable (μ (a, ⟨k, hk⟩)) :=
      Moduli.mk_eq_iff.2 ⟨φ⟩
    rw [e]; exact d
  · obtain ⟨⟨φ⟩, -⟩ := a6 a k hk b1 b2
    exact (h.stable _).of_iso φ.symm

/-- The class `[α]` belongs to `V(α, U, D, ε)`. -/
lemma mem_basicSet_self (hα : α.Admissible) (hst : α.IsStable) {𝒟 : SmallDiskStructure α.X}
    {U : Set (AlmostComplexStructure E2 α.X.S)} (hU : α.X.j ∈ U) {ε : ℝ} (hε : 0 < ε) :
    Moduli.mk α hα hst ∈ basicSet κ α 𝒟 U ε := by
  have hk : 𝒟.AgreesOn α.X.j := fun _ _ _ => rfl
  have e0 : Nonempty (MarkedSurface.Iso α (α.glue 𝒟 (κ.par 0) α.X.j hk)) := by
    rw [κ.par_zero]; exact ⟨α.glueZero 𝒟 α.X.j hk⟩
  obtain ⟨φ⟩ := e0
  have hd : α.marks ⊆ 𝒟.dom (κ.par 0) := by
    rw [κ.par_zero]; exact fun p _ x h => absurd rfl h
  have hi : InjOn (𝒟.proj (κ.par 0)) α.marks := by
    rw [κ.par_zero]; exact fun p _ q _ h => (α.glueZero 𝒟 α.X.j hk).φ.injective h
  refine ⟨0, α.X.j, hk, hα.glue hd hi, hst.of_iso φ, fun p => ?_, hU, Moduli.mk_eq_iff.2 ⟨φ⟩⟩
  change ‖(0 : ℂ)‖ < ε
  rwa [norm_zero]

lemma norm_gluingConst_lt_iff {a b : ℂ} (hb : b ≠ 0) :
    ‖gluingConst a‖ < ‖gluingConst b‖ ↔ ‖a‖ < ‖b‖ := by
  have hpi := Real.pi_pos
  by_cases ha : a = 0
  · subst ha
    rw [gluingConst_zero, norm_zero]
    exact iff_of_true (norm_pos_iff.2 (mt gluingConst_eq_zero_iff.1 hb)) (norm_pos_iff.2 hb)
  rw [norm_gluingConst ha, norm_gluingConst hb, Real.exp_lt_exp]
  constructor
  · intro h
    by_contra hab
    push Not at hab
    have h1 : glLength a ≤ glLength b := by
      rcases hab.eq_or_lt with h2 | h2
      · unfold glLength; rw [h2]
      · exact (expProfile_strictAnti (norm_pos_iff.2 hb) h2).le
    nlinarith
  · intro h
    have h1 : glLength b < glLength a := expProfile_strictAnti (norm_pos_iff.2 ha) h
    nlinarith

lemma norm_gluingConst_half_lt : ‖gluingConst (1 / 2 : ℝ)‖ < 1 / 2 := by
  have h0 : ((1 / 2 : ℝ) : ℂ) ≠ 0 := by norm_num
  have hpi := Real.pi_gt_three
  have he : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h1 : 1 ≤ glLength ((1 / 2 : ℝ) : ℂ) := by
    have h2 : ‖((1 / 2 : ℝ) : ℂ)‖ = 1 / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    have h3 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    unfold glLength expProfile
    rw [h2, show ((1 : ℝ) / 2)⁻¹ = 2 by norm_num, h3]
    nlinarith
  rw [norm_gluingConst h0]
  calc _ < Real.exp (-1) := Real.exp_lt_exp.2 (by nlinarith)
    _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
    _ < _ := by rw [one_div]; exact inv_strictAnti₀ two_pos he

/-- Every number `c` with `|c| < |c(ε)|` is `c(a)` with `|a| < ε`. -/
lemma exists_gluingConst_eq {ε : ℝ} (hε : 0 < ε) {c : ℂ} (hc : ‖c‖ < ‖gluingConst ε‖) :
    ∃ a, gluingConst a = c ∧ ‖a‖ < ε := by
  have hε0 : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have hlt : ∀ a, gluingConst a = c → ‖a‖ < ε := fun a ha => by
    rw [← ha, norm_gluingConst_lt_iff hε0, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hε] at hc
    exact hc
  suffices h : ∃ a, gluingConst a = c by
    obtain ⟨a, ha⟩ := h; exact ⟨a, ha, hlt a ha⟩
  by_cases hc0 : c = 0
  · exact ⟨0, by rw [hc0, gluingConst_zero]⟩
  have hcont : ContinuousOn (fun r : ℝ => ‖gluingConst r‖) (Icc 0 ε) :=
    (continuous_gluingConst.comp Complex.continuous_ofReal).norm.continuousOn
  obtain ⟨r, -, hr⟩ := intermediate_value_Icc hε.le hcont
    (show ‖c‖ ∈ Icc ‖gluingConst (0 : ℝ)‖ ‖gluingConst ε‖ from
      ⟨by rw [Complex.ofReal_zero, gluingConst_zero, norm_zero]; exact norm_nonneg _, hc.le⟩)
  have hr0 : gluingConst r ≠ 0 := norm_ne_zero_iff.1 (by
    rw [show ‖gluingConst r‖ = ‖c‖ from hr]; exact norm_ne_zero_iff.2 hc0)
  refine ⟨c / gluingConst r * r, ?_⟩
  rw [gluingConst_mul, div_mul_cancel₀ _ hr0]
  rw [norm_div, show ‖gluingConst r‖ = ‖c‖ from hr, div_self (norm_ne_zero_iff.2 hc0)]

/-- **The two gluing profiles**: `V(α, U, D, ε)` for the exponential profile is `V(α, U, D, ε')` for
the logarithmic profile, `ε' = e^{-2πφ(ε)}`. -/
theorem basicSet_exponential (𝒟 : SmallDiskStructure α.X)
    (U : Set (AlmostComplexStructure E2 α.X.S)) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) :
    basicSet .exponential α 𝒟 U ε = basicSet .logarithmic α 𝒟 U ‖gluingConst ε‖ := by
  have hε0 : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have hnε : ‖(ε : ℂ)‖ = ε := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
  have hhalf : ‖gluingConst ε‖ < 1 / 2 := by
    refine lt_of_le_of_lt ?_ norm_gluingConst_half_lt
    by_contra h
    push Not at h
    have h1 := (norm_gluingConst_lt_iff hε0).1 h
    rw [hnε, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)] at h1
    linarith
  have transfer : ∀ (a b : GluingPar α.X) (k : AlmostComplexStructure E2 α.X.S)
      (hk : 𝒟.AgreesOn k) (q : Moduli L),
      GluingProfile.exponential.par a = GluingProfile.logarithmic.par b →
      ((∃ h h', q = Moduli.mk (α.glue 𝒟 (GluingProfile.exponential.par a) k hk) h h') ↔
        ∃ h h', q = Moduli.mk (α.glue 𝒟 (GluingProfile.logarithmic.par b) k hk) h h') := by
    intro a b k hk q hab; rw [hab]
  ext q
  constructor
  · rintro ⟨a, k, hk, h, h', h1, h2, h3⟩
    have hlt : ∀ p, ‖gluingConst (a.1 p)‖ < ‖gluingConst ε‖ := fun p =>
      (norm_gluingConst_lt_iff hε0).2 (by rw [hnε]; exact h1 p)
    let b : GluingPar α.X := ⟨fun p => gluingConst (a.1 p), fun p => (hlt p).trans hhalf⟩
    obtain ⟨c, c', hq⟩ := (transfer a b k hk q rfl).1 ⟨h, h', h3⟩
    exact ⟨b, k, hk, c, c', hlt, h2, hq⟩
  · rintro ⟨b, k, hk, h, h', h1, h2, h3⟩
    choose a ha ha' using fun p => exists_gluingConst_eq hε (h1 p)
    let a' : GluingPar α.X := ⟨a, fun p => (ha' p).trans_le hε'⟩
    have hab : GluingProfile.exponential.par a' = GluingProfile.logarithmic.par b :=
      Subtype.ext (funext ha)
    obtain ⟨c, c', hq⟩ := (transfer a' b k hk q hab).2 ⟨h, h', h3⟩
    exact ⟨a', k, hk, c, c', ha', h2, hq⟩

/-- **Memoir Proposition 2.4**, from Propositions 2.7 and Theorems 2.13, 2.19: the sets
`V(α, U, D, ε)` are a basis of the DM-topology. -/
theorem isTopologicalBasis_dmBasis (h27 : Prop_2_7 L) (h213 : Theorem_2_13 L .exponential)
    (h219 : Theorem_2_19 L .exponential) :
    TopologicalSpace.IsTopologicalBasis (dmBasis L .exponential) := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    (fun V hV => TopologicalSpace.isOpen_generateFrom_of_mem hV) fun q W hq hW => ?_
  obtain ⟨α, hα, hst, rfl⟩ := q.exists_rep
  obtain ⟨𝔡, -⟩ := h27 α hα hst
  obtain ⟨G, -, -⟩ := exists_gluingData hα hst 𝔡 isOpen_univ (subset_univ _)
  obtain ⟨F, -, hF⟩ := h213 α hα hst G
  obtain ⟨U, ε, a1, a2, a3, a4, a5, a6, -⟩ :=
    exists_basicSet_subset hF (h219 α F hF) G.𝒟 G.off_marks hW hq
  exact ⟨_, ⟨α, G.𝒟, U, ε, ⟨hα, hst, G.mapsDisks, G.off_marks, a1, a2, a3, a4, a5⟩, rfl⟩,
    mem_basicSet_self hα hst a2 a4, a6⟩

end GWMemoir.General
