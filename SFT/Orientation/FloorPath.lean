import SFT.Orientation.SmoothFloorSet
import SFT.Orientation.BuildingPath
import SFT.Orientation.FacePoint

/-!
# A path from a building with several floors into the objects with one floor

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Sections 13.5, 15.1–15.5; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §6.6.

Let `T` be a chart centred at the object `x`, and `kfix` the retraction in the coordinates `((r, a, k), v)` over the kernel of the linear conditions. The ray `kcen + s·((1, 1, 0), 0)` has the gluing parameters
`r_m = a_e = s`. The retraction keeps `(r, a)`, the asymptotic constants and the twists at the interfaces. With `s = s₀ σ(t)`, `σ` the smooth step, one obtains an sc-smooth path `γ` with `γ(0) = x` whose
buildings have one floor and no nodes for `t > 0`.

* `rayK`, `rayV`: the ray, and its image under the retraction, relative to the centre.
* `rayV_mem`: the image is in the set `rayPts` of the points with positive gluing parameters and the twists of the building.
* **`FaceChart.exists_floorPath`**: the path `γ`, in every neighbourhood of `x`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT StrongBundle MPolyfold
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation Building Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

/-! ## 1. The ray -/

section Ray

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u}

variable (X 𝒜 h) in
/-- The direction `((1, 1, 0), 0)`. -/
def dirK : (KSrc X 𝒜 h) 0 := ((fun _ => (1 : ℝ), (fun _ => (1 : ℂ), 0)), 0)

theorem dirK_mem_smooth : dirK X 𝒜 h ∈ (KSrc X 𝒜 h).smooth :=
  (KSrc X 𝒜 h).mem_smooth_iff.2 fun m => ⟨((fun _ => (1 : ℝ), (fun _ => (1 : ℂ), 0)), 0), by
    refine (ScBanach.prod_toBase _ _ m _).trans (Prod.ext ((ScBanach.prod_toBase _ _ m _).trans (Prod.ext (ScBanach.const_toBase _ m _) ((ScBanach.prod_toBase _ _ m _).trans (Prod.ext (ScBanach.const_toBase _ m _) ?_)))) (ScBanach.const_toBase _ m _))
    exact map_zero _⟩

variable (X 𝒜 h) in
/-- The ray with the gluing parameters `r_m = a_e = s`. -/
def rayK (s : ℝ) : (KSrc X 𝒜 h) 0 := kcen X 𝒜 h + s • dirK X 𝒜 h

theorem rayK_zero : rayK X 𝒜 h 0 = kcen X 𝒜 h := by rw [rayK, zero_smul, add_zero]

theorem continuous_rayK : Continuous (rayK X 𝒜 h) := continuous_const.add (continuous_id.smul continuous_const)

theorem rayK_r (s : ℝ) (m : Fin X.B.top) : (rayK X 𝒜 h s).1.1 m = s := by
  change (0 : ℝ) + s * 1 = s
  rw [zero_add, mul_one]

theorem rayK_a (s : ℝ) (e : FloorNode X.B) : (rayK X 𝒜 h s).1.2.1 e = (s : ℂ) := by
  change (0 : ℂ) + s • (1 : ℂ) = s
  rw [zero_add, Complex.real_smul, mul_one]

theorem rayK_k (s : ℝ) : (rayK X 𝒜 h s).1.2.2 = (kcen X 𝒜 h).1.2.2 := by
  change (kcen X 𝒜 h).1.2.2 + s • (0 : (kerSp X 𝒜 h) 0) = _
  rw [smul_zero, add_zero]

theorem rayK_mem {s : ℝ} (hs : 0 ≤ s) : rayK X 𝒜 h s ∈ kquad X 𝒜 h := fun m => by rw [rayK_r]; exact hs

variable (C : SecCoord X 𝒜 h)

/-- The retraction does not change the asymptotic constants and the twists at the interfaces. -/
theorem par_kfix (p : (KSrc X 𝒜 h) 0) (z : IfacePair X.B) : (kerIncl X 𝒜 h 0 (kfix C p).1.2.2).1.1 z = (kerIncl X 𝒜 h 0 p.1.2.2).1.1 z := by
  have h1 : kerIncl X 𝒜 h 0 (kfix C p).1.2.2 = C.T.md (fun j => pjE C p.1.1 p.1.2.1 j (C.T.rd j (kerIncl X 𝒜 h 0 p.1.2.2))) (kerIncl X 𝒜 h 0 p.1.2.2) := congrArg (fun q : (PSrc X 𝒜 h) 0 => q.1.2.2) (inclK_kfix C p)
  rw [h1]
  exact (congrFun (congrArg Prod.fst (C.T.par_md _ _)) z).trans (C.T.rd_par z _)

/-- The point `kfix(kcen + s·((1,1,0),0)) - kcen`. -/
def rayV (s : ℝ) : (KSrc X 𝒜 h) 0 := kfix C (rayK X 𝒜 h s) - kcen X 𝒜 h

theorem rayV_r (s : ℝ) (m : Fin X.B.top) : (rayV C s).1.1 m = s := by
  change (rayK X 𝒜 h s).1.1 m - 0 = s
  rw [rayK_r, sub_zero]

theorem rayV_a (s : ℝ) (e : FloorNode X.B) : (rayV C s).1.2.1 e = (s : ℂ) := by
  change (rayK X 𝒜 h s).1.2.1 e - 0 = _
  rw [rayK_a, sub_zero]

theorem rayV_par (s : ℝ) (z : IfacePair X.B) : (kerIncl X 𝒜 h 0 (rayV C s).1.2.2).1.1 z = 0 := by
  have h1 : kerIncl X 𝒜 h 0 (rayV C s).1.2.2 = kerIncl X 𝒜 h 0 (kfix C (rayK X 𝒜 h s)).1.2.2 - kerIncl X 𝒜 h 0 (kcen X 𝒜 h).1.2.2 := map_sub (kerIncl X 𝒜 h 0) _ _
  rw [h1]
  change (kerIncl X 𝒜 h 0 (kfix C (rayK X 𝒜 h s)).1.2.2).1.1 z - (kerIncl X 𝒜 h 0 (kcen X 𝒜 h).1.2.2).1.1 z = 0
  rw [par_kfix, rayK_k, sub_self]

/-- **For `s > 0` the point is in `rayPts`**, if it is in `U`. -/
theorem rayV_mem {U : Set ((KSrc X 𝒜 h) 0)} {s : ℝ} (hs : 0 < s) (hU : rayV C s ∈ U) {v : (KSrc X 𝒜 h) 1} (hv : (KSrc X 𝒜 h).toBase 1 v = rayV C s) : v ∈ rayPts U := by
  refine ⟨hv ▸ hU, fun z => ?_, fun j => ?_⟩
  · rw [hv]
    exact congrArg (fun q : W4 => q.2.2.2) (rayV_par C s z)
  · change Filler.evN X (pvL X 𝒜 h ((KSrc X 𝒜 h).toBase 1 v)) j ∈ rayP X j
    rw [hv]
    cases j with
    | inl z => change 0 < (rayV C s).1.1 _; rw [rayV_r]; exact hs
    | inr e => change 0 < ((rayV C s).1.2.1 e).re ∧ ((rayV C s).1.2.1 e).im = 0; rw [rayV_a]; exact ⟨hs, Complex.ofReal_im s⟩

end Ray

/-! ## 2. The path -/

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)}

variable {x : a.S.A.Obj} {T : ChartTriv a x} {𝒜 : Ambient J (emC T.i.X.L)} {h : (endSystem δ T.i.X.hB).IsSmoothCylMap J.Jtilde T.i.X.B.a T.i.X.B.u} {C : SecCoord T.i.X 𝒜 h} {Fc : FibreChange C}
  {𝒱₀ : Set (T.i.X.Sp 0)} {𝒰 : Set ((KSrc T.i.X 𝒜 h) 0)}

/-- **A path from the centre of a chart into the objects with one floor and no nodes.** Let `x` be the centre of the chart `T`, `N` a neighbourhood of `x` and `U` a neighbourhood of `0` in the coordinates around
the centre. There is an sc-smooth path `γ` in `N` with `γ(0) = x` such that for `t > 0` the building of `γ(t)` has one floor and no nodes. In the coordinates `γ(t)` is `kcen + v(t)`, where `v` is sc-smooth,
`v(0) = 0`, and `v(t)` is in `rayPts U` for `t > 0`. -/
theorem FaceChart.exists_floorPath (Fch : FaceChart C Fc T.i.D 𝒱₀ 𝒰) (hV : ∀ p : T.i.X.Space, p.down.1 ∈ 𝒱₀ → p ∈ T.V') (hc : (T.pt x).1 = T.i.X.center)
    {U : Set ((KSrc T.i.X 𝒜 h) 0)} (hU : IsRelOpenInQuadrant (KSrc T.i.X 𝒜 h) (kquad T.i.X 𝒜 h) U) (h0 : 0 ∈ U) {N : Set a.S.A.Obj} (hN : IsOpen N) (hx : x ∈ N) :
    ∃ (γ : (Fin 1 → ℝ) → a.S.A.Obj) (v : (Fin 1 → ℝ) → (KSrc T.i.X 𝒜 h) 1), (rnPolyfold 1).IsScSmoothMap a.S.A.X.PObj γ ∧ γ (pt1 0) = x ∧ (∀ q, γ q ∈ N ∩ T.V ∧ (T.pt (γ q)).1 ∈ Fch.N) ∧
      (∀ t : ℝ, 0 < t → γ (pt1 t) ∈ floorSet a) ∧ IsScSmooth (E := rnSc 1) (F := KSrc T.i.X 𝒜 h) univ (fun q => (KSrc T.i.X 𝒜 h).toBase 1 (v q)) ∧ Continuous v ∧ v (pt1 0) = 0 ∧
      (∀ t : ℝ, 0 < t → v (pt1 t) ∈ rayPts U) ∧ ∀ q, projK (C.inv (T.pt (γ q)).1) = kcen T.i.X 𝒜 h + (KSrc T.i.X 𝒜 h).toBase 1 (v q) := by
  classical
  have hd := T.iso.base
  have hU1 := isScDomain_univ (rnSc 1)
  have hcr : kfix C (kcen T.i.X 𝒜 h) = kcen T.i.X 𝒜 h := (Fch.eq_kfix _).symm.trans (Fch.r.apply_eq_self_of_mem_retract Fch.cen_mem)
  have hcU : kcen T.i.X 𝒜 h ∈ Fch.r.U := Fch.r.retract_subset Fch.cen_mem
  -- the points of the chart, and the objects
  let g : (KSrc T.i.X 𝒜 h) 0 → T.i.X.Sp 0 := fun u => C.fwd (inclK (Fch.r u))
  have hgO : ∀ u ∈ Fch.r.U, g u ∈ T.i.X.O ∩ Fch.N := fun u hu => Fch.maps_g _ (Fch.r.apply_mem_retract hu)
  let P : (KSrc T.i.X 𝒜 h) 0 → T.i.X.Space := fun u => T.i.X.coordChart.symm (g u)
  have hP : ∀ u (hu : u ∈ Fch.r.U), P u = ULift.up ⟨g u, (hgO u hu).1⟩ := fun u hu => coordChart_symm _
  have hPV : ∀ u ∈ Fch.r.U, P u ∈ T.V' := fun u hu => hV _ (by rw [hP u hu]; exact Fch.sub_N (hgO u hu).2)
  have hψ : ∀ u (hu : u ∈ Fch.r.U), T.ψ (T.ψinv (P u)) = ULift.up ⟨g u, (hgO u hu).1⟩ := fun u hu => (hd.right_inv _ (hPV u hu)).trans (hP u hu)
  have hgc : g (kcen T.i.X 𝒜 h) = T.i.X.center := by
    change C.fwd (inclK (Fch.r (kcen T.i.X 𝒜 h))) = _
    rw [Fch.eq_kfix, hcr, inclK_kcen C, C.fwd_cen]
  have hPc : T.ψinv (P (kcen T.i.X 𝒜 h)) = x := by
    have h1 : P (kcen T.i.X 𝒜 h) = T.ψ x := (hP _ hcU).trans (congrArg ULift.up (Subtype.ext (hgc.trans hc.symm)))
    rw [h1]; exact hd.left_inv x T.mem
  -- continuity at the centre
  have hgc' : ContinuousOn g Fch.r.U := Fch.smooth_g.isSc1.isSc0.continuousOn_base
  have hPcont : ContinuousOn P Fch.r.U := by
    have h1 : IsInducing fun p : T.i.X.Space => p.down.1 := IsInducing.subtypeVal.comp Homeomorph.ulift.isInducing
    refine h1.continuousOn_iff.2 (hgc'.congr fun u hu => ?_)
    change (P u).down.1 = g u
    rw [hP u hu]
  have hObj : ContinuousOn (fun u => T.ψinv (P u)) Fch.r.U := hd.isScSmoothOn_inv.continuousOn.comp hPcont hPV
  have hrs : IsScSmooth (E := KSrc T.i.X 𝒜 h) (F := KSrc T.i.X 𝒜 h) Fch.r.U Fch.r := Fch.r.isScSmooth
  have hrc : ContinuousOn Fch.r Fch.r.U := hrs.isSc1.isSc0.continuousOn_base
  obtain ⟨G₁, hG₁, e₁⟩ := Fch.r.relOpen.relOpen
  obtain ⟨G₂, hG₂, e₂⟩ := hU.relOpen
  have t0 : Tendsto (rayK T.i.X 𝒜 h) (𝓝[≥] 0) (𝓝[Fch.r.U] (kcen T.i.X 𝒜 h)) := by
    have h1 : Tendsto (rayK T.i.X 𝒜 h) (𝓝[≥] 0) (𝓝 (kcen T.i.X 𝒜 h)) := by
      have := (continuous_rayK (X := T.i.X) (𝒜 := 𝒜) (h := h)).tendsto 0
      rw [rayK_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine tendsto_nhdsWithin_iff.2 ⟨h1, ?_⟩
    have h2 : kcen T.i.X 𝒜 h ∈ G₁ := (e₁ ▸ hcU : kcen T.i.X 𝒜 h ∈ G₁ ∩ kquad T.i.X 𝒜 h).1
    filter_upwards [h1.eventually (hG₁.mem_nhds h2), self_mem_nhdsWithin] with s hs hs0
    rw [e₁]; exact ⟨hs, rayK_mem hs0⟩
  have ev1 : ∀ᶠ s in 𝓝[≥] (0 : ℝ), T.ψinv (P (rayK T.i.X 𝒜 h s)) ∈ N :=
    ((hObj _ hcU).tendsto.comp t0).eventually (hN.mem_nhds (by rw [hPc]; exact hx))
  have ev2 : ∀ᶠ s in 𝓝[≥] (0 : ℝ), rayV C s ∈ G₂ := by
    have h1 : Tendsto (fun s => Fch.r (rayK T.i.X 𝒜 h s) - kcen T.i.X 𝒜 h) (𝓝[≥] 0) (𝓝 (Fch.r (kcen T.i.X 𝒜 h) - kcen T.i.X 𝒜 h)) := ((hrc _ hcU).tendsto.comp t0).sub_const _
    rw [Fch.eq_kfix, hcr, sub_self] at h1
    filter_upwards [h1.eventually (hG₂.mem_nhds (e₂ ▸ h0 : (0 : (KSrc T.i.X 𝒜 h) 0) ∈ G₂ ∩ kquad T.i.X 𝒜 h).1)] with s hs
    rwa [Fch.eq_kfix] at hs
  have ev0 : ∀ᶠ s in 𝓝[≥] (0 : ℝ), rayK T.i.X 𝒜 h s ∈ Fch.r.U := (tendsto_nhdsWithin_iff.1 t0).2
  obtain ⟨s₀, hs₀, hs⟩ := (mem_nhdsGE_iff_exists_Icc_subset (a := (0 : ℝ))).1 (ev0.and (ev1.and ev2))
  replace hs₀ : 0 < s₀ := hs₀
  -- the path
  let σ : (Fin 1 → ℝ) → ℝ := fun q => s₀ * Real.smoothTransition (q 0)
  have hσ : ∀ q, σ q ∈ Icc 0 s₀ := fun q => ⟨mul_nonneg hs₀.le (Real.smoothTransition.nonneg _), mul_le_of_le_one_right hs₀.le (Real.smoothTransition.le_one _)⟩
  have hσ0 : σ (pt1 0) = 0 := by change s₀ * Real.smoothTransition 0 = 0; rw [Real.smoothTransition.zero, mul_zero]
  have hσp : ∀ t : ℝ, 0 < t → 0 < σ (pt1 t) := fun t ht => mul_pos hs₀ (Real.smoothTransition.pos_of_pos ht)
  have hS : IsScSmooth (E := rnSc 1) (F := KSrc T.i.X 𝒜 h) univ fun q => rayK T.i.X 𝒜 h (σ q) := by
    have h1 : IsScSmooth (E := rnSc 1) (F := KSrc T.i.X 𝒜 h) univ fun _ => kcen T.i.X 𝒜 h := isScSmooth_const_of_mem_smooth hU1 kcen_mem_smooth
    have h2 : IsScSmooth (E := rnSc 1) (F := KSrc T.i.X 𝒜 h) univ fun _ => dirK T.i.X 𝒜 h := isScSmooth_const_of_mem_smooth hU1 dirK_mem_smooth
    have h3 : IsScSmooth (E := rnSc 1) (F := ScBanach.const ℝ) univ σ :=
      IsScSmooth.of_contDiffOn_finiteDimensional (V := ℝ) hU1 ((contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_apply ℝ ℝ (0 : Fin 1)))).contDiffOn)
    exact h1.add hU1 (h3.smul hU1 h2)
  have hSU : ∀ q, rayK T.i.X 𝒜 h (σ q) ∈ Fch.r.U := fun q => (hs (hσ q)).1
  have hV1 : IsScSmooth (E := rnSc 1) (F := KSrc T.i.X 𝒜 h) univ fun q => rayV C (σ q) := by
    have h1 : IsScSmooth (E := rnSc 1) (F := KSrc T.i.X 𝒜 h) univ fun q => Fch.r (rayK T.i.X 𝒜 h (σ q)) := IsScSmooth.comp hU1 Fch.r.isScDomain hrs hS fun q _ => hSU q
    have h2 : IsScSmooth (E := rnSc 1) (F := KSrc T.i.X 𝒜 h) univ fun _ => -kcen T.i.X 𝒜 h := isScSmooth_const_of_mem_smooth hU1 (neg_mem kcen_mem_smooth)
    refine (h1.add hU1 h2).congr hU1 fun q _ => ?_
    rw [Fch.eq_kfix, ← sub_eq_add_neg]; rfl
  have h01 := hV1.isSc1.isSc0
  let v : (Fin 1 → ℝ) → (KSrc T.i.X 𝒜 h) 1 := levelMap (E := rnSc 1) (F := KSrc T.i.X 𝒜 h) (fun q => rayV C (σ q)) 1
  have hv : ∀ q, (KSrc T.i.X 𝒜 h).toBase 1 (v q) = rayV C (σ q) := fun q => h01.toBase_levelMap (m := 1) (x := q) (mem_univ _)
  have hγψ : ∀ q, T.ψ (T.ψinv (P (rayK T.i.X 𝒜 h (σ q)))) = ULift.up ⟨g (rayK T.i.X 𝒜 h (σ q)), (hgO _ (hSU q)).1⟩ := fun q => hψ _ (hSU q)
  have hγV : ∀ q, T.ψinv (P (rayK T.i.X 𝒜 h (σ q))) ∈ T.V := fun q => hd.symm.mapsTo (hPV _ (hSU q))
  refine ⟨fun q => T.ψinv (P (rayK T.i.X 𝒜 h (σ q))), v, ?_, ?_, fun q => ⟨⟨(hs (hσ q)).2.1, hγV q⟩, ?_⟩, fun t ht => ?_, ?_, ?_, ?_, fun t ht => ?_, fun q => ?_⟩
  · have h1 : (rnPolyfold 1).IsScSmoothMap T.i.X.polyfold fun q => P (rayK T.i.X 𝒜 h (σ q)) :=
      isScSmoothMap_rn_chart_symm isChart_coordChart (IsScSmooth.comp hU1 Fch.r.isScDomain Fch.smooth_g hS fun q _ => hSU q) fun q => (hgO _ (hSU q)).1
    exact hd.isScSmoothOn_inv.comp h1 fun q _ => hPV _ (hSU q)
  · change T.ψinv (P (rayK T.i.X 𝒜 h (σ (pt1 0)))) = x
    rw [hσ0, rayK_zero, hPc]
  · change (T.ψ (T.ψinv (P (rayK T.i.X 𝒜 h (σ q))))).down.1 ∈ Fch.N
    rw [hγψ q]; exact (hgO _ (hSU q)).2
  · refine (mem_floorSet_iff_unbroken T (hγV _)).2 ?_
    rw [hγψ]
    have h1 : ∀ s, (g (rayK T.i.X 𝒜 h s)).1.1 = (rayK T.i.X 𝒜 h s).1.1 := fun s => by
      change (Fch.r (rayK T.i.X 𝒜 h s)).1.1 = _
      rw [Fch.eq_kfix]; rfl
    have h2 : ∀ s, (g (rayK T.i.X 𝒜 h s)).1.2.1 = (rayK T.i.X 𝒜 h s).1.2.1 := fun s => by
      change (Fch.r (rayK T.i.X 𝒜 h s)).1.2.1 = _
      rw [Fch.eq_kfix]; rfl
    refine ⟨fun m => ?_, fun e => ?_⟩
    · change (g (rayK T.i.X 𝒜 h (σ (pt1 t)))).1.1 m ≠ 0
      rw [h1, rayK_r]; exact (hσp t ht).ne'
    · change (g (rayK T.i.X 𝒜 h (σ (pt1 t)))).1.2.1 e ≠ 0
      rw [h2, rayK_a]; exact Complex.ofReal_ne_zero.2 (hσp t ht).ne'
  · exact hV1.congr hU1 fun q _ => (hv q).symm
  · have h1 := h01.continuousOn 1
    exact continuousOn_univ.1 (h1.mono fun q _ => mem_univ _)
  · refine (KSrc T.i.X 𝒜 h).toBase_injective 1 ?_
    rw [hv, hσ0, map_zero, rayV, rayK_zero, hcr, sub_self]
  · refine rayV_mem C (hσp t ht) ?_ (hv _)
    rw [e₂]
    exact ⟨(hs (hσ _)).2.2, fun m => by rw [rayV_r]; exact (hσ _).1⟩
  · change projK (C.inv (T.ψ (T.ψinv (P (rayK T.i.X 𝒜 h (σ q))))).down.1) = _
    rw [hγψ q, hv]
    change projK (C.inv (C.fwd (inclK (Fch.r (rayK T.i.X 𝒜 h (σ q)))))) = _
    rw [Fch.inv_g _ (Fch.r.apply_mem_retract (hSU q)), Fch.eq_kfix, rayV, add_sub_cancel]

end SFT
