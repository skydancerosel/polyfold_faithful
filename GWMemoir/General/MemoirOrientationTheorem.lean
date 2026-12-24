import GWMemoir.General.MemoirOrientation
import GWMemoir.General.MemoirLinearization
import GWMemoir.P1OrNCon

/-!
# The orientation of Theorem 1.12 is the orientation of Appendix 5.11

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248, no. 1179 (2017),
Appendix 5.11: Theorem 5.34, Propositions 5.45, 5.53 and 5.54, (5.88)–(5.91).

At a smooth map `w` on a surface without nodes the memoir orients the determinant line of the linearization of `∂̄_J` by the orientation
`o_{L_q}` of the operator `L_q` of (5.90), and then shows that these orientations are continuous and extend to the nodal maps.  In
`MemoirOrientation` the orientation `o_{L_q}` is `GoodData.memoirOr`, an orientation of `DET` over the class `GoodData.crClass` of all operators
which differ from `D f̂(q)` by a compact operator.  This file shows two things.

**The operator `L_q` belongs to the class** (`GoodData.linearizedAt_mem_crClass`): read in the chart it is `Θ_q⁻¹ ∘ L_q ∘ Φ~_q`, with the maps
`Θ_q` and `Φ~_q` of (5.88) and (5.91).  So does the linearized Cauchy–Riemann operator `D_w`, extended by `0` on the deformations
(`GoodData.linearizedCR_mem_crClass`).  So `GoodData.memoirOr` is an orientation of the determinant line of the operator `L_q` of the memoir.

**The memoir's values determine the orientation** (`eq_gwOrientation_of_memoir`): a continuous orientation of `∂̄_J` which is preserved by the
morphisms and which is `o_{L_q}` at the smooth maps on surfaces without nodes is the orientation `gwOrientation` of Theorem 1.12.  With
`gwOrientation_eq_memoirOr` this gives `isMemoirOrientation_iff_eq_gwOrientation`: `gwOrientation` is the only orientation with these properties.

*Which points are used.*  `IsMemoirOrientation` prescribes the value at `w` only if there are constraints `H'` as in the memoir, that is,
`J`-invariant complements `H'_z` of `im T_z w`, `z ∈ Σ`, such that `H'_z ⊕ T_z S → T_{w(z)}Q` preserves the orientations.  They exist if `Σ` is a
stab-set for `w` (Definition 5.43).  A chart may also contain maps `w` for which `im T_z w` is a complex line with the opposite orientation,
and then there is no such `H'_z`.  But the maps with constraints are dense in the chart (`exists_hasConstraints_near`): a small change of the
differentials of `w` at the points of `Σ` is enough.  So the values at the other maps, and at the nodal maps, follow by continuity.

*The proof of the density.*  Let `A = T_z w`.  If `A x` and `A (j x)` are linearly independent over `ℂ`, there is a complement `H'_z`
(`exists_posComplement_of_independent`).  Otherwise one adds to `w` a small section which vanishes at `z` and whose derivative `B` satisfies `B x = 0`
and `B (j x) ∉ ℂ · A x`; for `dim Q = 2` the space `H'_z` is `0`, and nothing has to be changed.

## Main results

* `IsCentre.exists_smooth_section_jet`: smooth sections with a given derivative at a point;
* `GoodData.exists_variation`, `GoodData.exists_variation_posConstraints`: variations of the differentials at the points of `Σ`;
* `orientation_eq_of_near`: two orientations which agree at points arbitrarily near to `x` agree at `x`;
* **`GoodData.linearizedAt_mem_crClass`**, `GoodData.linearizedCR_mem_crClass`: `L_q` and `D_w` belong to the class;
* `IsInvariantOrientation`: the continuous orientations of `∂̄_J` which are preserved by the morphisms;
* `exists_hasConstraints_near`: the maps with constraints `H'` are dense;
* **`eq_gwOrientation_of_memoir`**, **`isMemoirOrientation_iff_eq_gwOrientation`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology Real
open Set Function Filter Module TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.StrongRetr
  Polyfold.StrongBundle Polyfold.ChartPoint
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

/-! ## 1. Smooth sections with a given derivative, and variations of the parameter -/

section Jets

open HolAtlas

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]


/-- **Smooth sections with a given 1-jet.** -/
theorem IsCentre.exists_smooth_section_jet {m : ℕ} {X : NodalSurface m} {u : X.S → Q}
    {A : HolAtlas (E := E) X u} {δ : ℕ → ℝ} (h : IsCentre A δ) {y : X.S} (hy : y ∉ nodalPts X)
    {N : Set X.S} (hN : N ∈ 𝓝 y) {ψ : OpenPartialHomeomorph Q E} (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    (hyψ : u y ∈ ψ.source) (B : E2 →L[ℝ] E) :
    ∃ v ∈ h.sections.smooth, (h.sec v y : E) = 0 ∧ (∀ z ∉ N, (h.sec v z : E) = 0) ∧
      ∃ e : X.S → E, (∀ᶠ z in 𝓝 y, rd ψ (u z) (h.sec v z) = e z) ∧
        HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E) e y B := by
  obtain ⟨a₀, hya, haN, -, hn⟩ := exists_patch (E := E) h.smooth.continuous y
    (inter_mem hN (h.smooth.continuous.continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds hyψ)))
  let a : Patch E u := ⟨a₀.κ, a₀.hol, ψ, hψ, fun z hz => (haN hz).2, a₀.node⟩
  have hya' : y ∈ a.κ.source := hya
  obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E2)) y).mem_iff.1
    (a.κ.open_source.mem_nhds hya')
  have hκs := a.hol.smooth y hya'
  have hκd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) a.κ y := hκs.mdifferentiableAt (by simp)
  have hκi : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) a.κ.symm (a.κ y) :=
    (a.hol.smooth_symm _ (a.κ.map_source hya')).mdifferentiableAt (by simp)
  let S : ℂ →L[ℝ] E2 := dAt a.κ.symm (a.κ y)
  let R : E2 →L[ℝ] ℂ := dAt a.κ y
  have hSR : S.comp R = ContinuousLinearMap.id ℝ E2 := by
    have h1 := dAt_comp (f := a.κ) (g := a.κ.symm) (x := y) hκi hκd
    rw [← h1, ← dAt_id y]
    exact dAt_congr (eventually_of_mem (a.κ.open_source.mem_nhds hya') fun z hz => a.κ.left_inv hz)
  let ℓ : ℂ →L[ℝ] E := B.comp S
  let e : X.S → E := fun z => b z • ℓ (a.κ z - a.κ y)
  let η : Section E X := a.secOf e
  have hoff : ∀ z ∉ tsupport b, e z = 0 := fun z hz => by
    change b z • _ = 0
    rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]
  have hes : ∀ z ∈ a.κ.source, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ e z := fun z hz =>
    (b.contMDiff z).smul (ℓ.contDiff.contDiffAt.comp_contMDiffAt ((a.hol.smooth z hz).sub contMDiffAt_const))
  have h1 : ∀ n, SecClass (3 + n) (δ n) u η := fun n =>
    Patch.secClass_secOf (isClosed_tsupport _).isCompact hb hoff (fun z hz =>
      Patch.PtAt.of_smooth hz (eventually_of_mem (a.κ.open_source.mem_nhds hz) fun w hw => (hes w hw).sub contMDiffAt_const)
        (fun _ => sub_self _) (h.nonneg n) (h.lt n)) (h.nonneg n)
  have h2 : ∀ z, z ∉ a.κ.source → (η z : E) = 0 := fun z hz => if_neg hz
  have h3 : ∀ z ∈ nodalPts X, (η z : E) = 0 := fun z hz => h2 z fun hza => hy (hn z hza hz ▸ hz)
  have hm : IsMatchingSection X η := fun z w hzw => by
    rw [h3 z ⟨_, hzw, Sym2.mem_mk_left _ _⟩, h3 w ⟨_, hzw, Sym2.mem_mk_right _ _⟩]
  obtain ⟨v, hv⟩ := h.exists_sec_eq hm (h1 0)
  have hηe : ∀ z ∈ a.κ.source, (η z : E) = rdInv ψ (u z) (e z) := fun z hz => if_pos hz
  have he0 : e y = 0 := by change b y • ℓ (a.κ y - a.κ y) = 0; rw [sub_self, map_zero, smul_zero]
  refine ⟨v, h.sections.mem_smooth_iff.2 fun n => h.mem_sections_level.2 (hv ▸ h1 n), ?_, fun z hz => ?_, e, ?_, ?_⟩
  · rw [hv, hηe y hya', he0, map_zero]
  · rw [hv]; exact h2 z fun hza => hz (haN hza).1
  · filter_upwards [a.κ.open_source.mem_nhds hya'] with z hz
    rw [hv]
    refine (congrArg (rd ψ (u z)) (hηe z hz)).trans (rd_rdInv hψ (a.image z hz) _)
  · have h4 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun z => ℓ (a.κ z - a.κ y)) y (ℓ.comp R) := by
      have h7 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (fun z => a.κ z - a.κ y) y R := by
        have h8 := hκd.hasMFDerivAt.sub (hasMFDerivAt_const (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, ℂ)) (a.κ y) y)
        exact h8.congr_mfderiv (sub_zero _)
      exact (ℓ.hasFDerivAt.hasMFDerivAt (x := a.κ y - a.κ y)).comp y h7
    have h5 : e =ᶠ[𝓝 y] fun z => ℓ (a.κ z - a.κ y) := by
      filter_upwards [b.eventuallyEq_one] with z hz
      change b z • _ = _
      rw [hz]; exact one_smul _ _
    have h6 : ℓ.comp R = B := by
      change (B.comp S).comp R = B
      rw [ContinuousLinearMap.comp_assoc, hSR, ContinuousLinearMap.comp_id]
    rw [← h6]
    exact h4.congr_of_eventuallyEq h5

section Chart

variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {L : LocalAddition E Q}
  {ψ : OpenPartialHomeomorph Q E} {z : X.S}

/-- **The differential of `exp_u(η + ε ζ)` at a zero of `ζ`** is affine in `ε`. -/
private lemma dAt_expMap_add (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (honto : ψ.target = univ)
    (hL : ∀ x : TangentBundle 𝓘(ℝ, E) Q, x.proj ∈ ψ.source → ‖ψ x.proj‖ < 4 → L.ex x = chartAdd ψ x)
    (hu : ContinuousAt u z) (hz : u z ∈ ψ.source) (hz' : ‖ψ (u z)‖ < 4) {η ζ : Section E X}
    (h1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) (expMap L u η) z) (h0 : (ζ z : E) = 0) {e : X.S → E} {B : E2 →L[ℝ] E}
    (he : ∀ᶠ y in 𝓝 z, rd ψ (u y) (ζ y) = e y)
    (hB : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E) e z ((rd ψ (expMap L u η z)).comp B)) (ε : ℝ) :
    expMap L u (η + ε • ζ) z = expMap L u η z ∧
      (dAt (expMap L u (η + ε • ζ)) z : E2 →L[ℝ] E) = dAt (expMap L u η) z + ε • B := by
  have hs := isSmoothChart_of_mem_maximalAtlas hψ
  set q := expMap L u η z with hq
  have hqs : q ∈ ψ.source := (rd_expMap honto hL hz hz' η).1
  have c1 : ∀ᶠ y in 𝓝 z, u y ∈ ψ.source := hu.eventually_mem (ψ.open_source.mem_nhds hz)
  have c2 : ∀ᶠ y in 𝓝 z, ‖ψ (u y)‖ < 4 :=
    (ContinuousAt.comp (f := u) (ψ.continuousAt hz) hu).norm.eventually_lt_const hz'
  have h2 : ∀ y, u y ∈ ψ.source → ‖ψ (u y)‖ < 4 →
      expMap L u (η + ε • ζ) y = ψ.symm (ψ (expMap L u η y) + ε • rd ψ (u y) (ζ y)) := fun y b1 b2 => by
    obtain ⟨d1, d2⟩ := rd_expMap honto hL b1 b2 (η + ε • ζ)
    rw [← ψ.left_inv d1, d2, (rd_expMap honto hL b1 b2 η).2]
    have : rd ψ (u y) ((η + ε • ζ) y) = rd ψ (u y) (η y) + ε • rd ψ (u y) (ζ y) := by
      change rd ψ (u y) ((η y : E) + ε • (ζ y : E)) = _
      rw [map_add, map_smul]
    rw [this, add_assoc]
  have hv : expMap L u (η + ε • ζ) z = q := by
    rw [h2 z hz hz', h0, map_zero, smul_zero, add_zero]; exact ψ.left_inv hqs
  refine ⟨hv, ?_⟩
  have hev : expMap L u (η + ε • ζ) =ᶠ[𝓝 z] fun y => ψ.symm (ψ (expMap L u η y) + ε • e y) := by
    filter_upwards [c1, c2, he] with y b1 b2 b3
    rw [h2 y b1 b2, b3]
  have he0 : e z = 0 := by rw [← he.self_of_nhds, h0, map_zero]
  have hg0 : ψ (expMap L u η z) + ε • e z = ψ q := by rw [he0, smul_zero, add_zero]
  let A : E2 →L[ℝ] E := dAt (expMap L u η) z
  have a2 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun y => ψ (expMap L u η y)) z ((rd ψ q).comp A) :=
    (MDifferentiableAt.hasMFDerivAt ((hs.mdiff hqs).comp z h1)).congr_mfderiv (dAt_comp (f := expMap L u η) (g := ψ) (hs.mdiff hqs) h1)
  let G : X.S → E := fun y => ψ (expMap L u η y) + ε • e y
  have hG : G z = ψ q := hg0
  have a3 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E) G z ((rd ψ q).comp A + ε • (rd ψ q).comp B) := a2.add (hB.const_smul ε)
  have a4 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) ψ.symm (G z) := by
    rw [hG]
    exact (hs.contMDiffAt_symm (ψ.map_source hqs)).mdifferentiableAt (by simp)
  have a5 : (dAt (fun y => ψ.symm (G y)) z : E2 →L[ℝ] E) = (rdInv ψ q).comp ((rd ψ q).comp A + ε • (rd ψ q).comp B) := by
    refine (dAt_comp (f := G) (g := ψ.symm) a4 a3.mdifferentiableAt).trans ?_
    rw [hG]
    exact congrArg (fun T : E2 →L[ℝ] E => (rdInv ψ q).comp T) a3.mfderiv
  refine (dAt_congr hev).trans (a5.trans ?_)
  change _ = A + ε • B
  refine ContinuousLinearMap.ext fun x => ?_
  simp only [ContinuousLinearMap.comp_apply, _root_.add_apply, _root_.smul_apply, map_add, map_smul]
  rw [rdInv_rd hψ hqs, rdInv_rd hψ hqs]

end Chart

namespace GoodData

variable [T2Space Q] {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)} (D : GoodData α)
  {J : AlmostComplexStructure E Q}

/-- The chart `ψ_{u(z)}` at the points of `Σ`. -/
private lemma chart_facts' (i : Fin D.constr.ns) :
    (D.T.chart (α.u (D.constr.pt i)) ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) ∧
    (D.T.chart (α.u (D.constr.pt i))).target = univ ∧
    (∀ x : TangentBundle 𝓘(ℝ, E) Q, x.proj ∈ (D.T.chart (α.u (D.constr.pt i))).source →
      ‖D.T.chart (α.u (D.constr.pt i)) x.proj‖ < 4 → D.L.ex x = chartAdd (D.T.chart (α.u (D.constr.pt i))) x) ∧
    α.u (D.constr.pt i) ∈ (D.T.chart (α.u (D.constr.pt i))).source ∧
    ‖D.T.chart (α.u (D.constr.pt i)) (α.u (D.constr.pt i))‖ < 4 := by
  have hm := TargetCharts.value_mem (D.constr_pt_mem i)
  have hs := D.T.smooth _ hm
  refine ⟨OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ hs.smooth hs.smooth_symm, D.T.target_univ _ hm,
    D.ex_eq _ hm, D.T.mem_source _ hm, ?_⟩
  rw [D.T.center _ hm, norm_zero]; norm_num

/-- **Variations of the 1-jets at the points of `Σ`.** -/
theorem exists_variation {p : D.ParSp 0}
    (hinj : ∀ i, Injective (dAt (D.mapOf p) (D.constr.pt i) : E2 →L[ℝ] E)) (B : Fin D.constr.ns → E2 →L[ℝ] E) :
    ∃ w ∈ D.Eu.smooth, ∀ (ε : ℝ) (i : Fin D.constr.ns),
      D.mapOf (p + ε • D.etaInc w) (D.constr.pt i) = D.mapOf p (D.constr.pt i) ∧
        (dAt (D.mapOf (p + ε • D.etaInc w)) (D.constr.pt i) : E2 →L[ℝ] E) = dAt (D.mapOf p) (D.constr.pt i) + ε • B i := by
  have hns : ∀ i, D.constr.pt i ∉ nodalPts α.dom := fun i hi =>
    D.stab.toIsPartialStabilization.notMem_special (D.constr_pt_mem i) (Or.inr hi)
  have hptinj : Injective D.constr.pt := fun i j hij =>
    D.stabFinset.equivFin.symm.injective (Subtype.ext hij)
  have hN : ∀ i, ∃ N ∈ 𝓝 (D.constr.pt i), IsClosed N ∧ ∀ j, j ≠ i → D.constr.pt j ∉ N := fun i => by
    have h1 : (⋃ j ∈ ({i}ᶜ : Set (Fin D.constr.ns)), {D.constr.pt j})ᶜ ∈ 𝓝 (D.constr.pt i) := by
      refine ((toFinite _).isClosed_biUnion fun j _ => isClosed_singleton).isOpen_compl.mem_nhds ?_
      simp only [mem_compl_iff, mem_iUnion, not_exists, mem_singleton_iff]
      exact fun j hj h => hj (hptinj h.symm)
    obtain ⟨N, a1, a2, a3⟩ := exists_mem_nhds_isClosed_subset h1
    exact ⟨N, a1, a2, fun j hj h => a3 h (mem_biUnion hj rfl)⟩
  choose N hN1 hN2 hN3 using hN
  choose v hvs hv0 hvN e he hB using fun i => D.centre.exists_smooth_section_jet (hns i) (hN1 i) (D.chart_facts' i).1
    (D.chart_facts' i).2.2.2.1 ((rd (D.T.chart (α.u (D.constr.pt i))) (D.mapOf p (D.constr.pt i))).comp (B i))
  let w₀ : D.centre.sections 0 := ∑ i, v i
  have hsum : ∀ y, (D.centre.sec w₀ y : E) = ∑ i, (D.centre.sec (v i) y : E) := fun y => by
    change (D.centre.sec (∑ i, v i) y : E) = _
    rw [map_sum]
    exact map_sum (Pi.evalAddMonoidHom (fun _ : α.dom.S => E) y) (fun i => D.centre.sec (v i)) Finset.univ
  have hoff : ∀ i j, j ≠ i → ∀ᶠ y in 𝓝 (D.constr.pt i), (D.centre.sec (v j) y : E) = 0 := fun i j hj =>
    eventually_of_mem ((hN2 j).isOpen_compl.mem_nhds (hN3 j i hj.symm)) fun y hy => hvN j y hy
  have hloc : ∀ i, ∀ᶠ y in 𝓝 (D.constr.pt i), (D.centre.sec w₀ y : E) = D.centre.sec (v i) y := fun i => by
    have h1 : ∀ᶠ y in 𝓝 (D.constr.pt i), ∀ j, j ≠ i → (D.centre.sec (v j) y : E) = 0 :=
      eventually_all.2 fun j => by
        by_cases hj : j = i
        · exact Eventually.of_forall fun _ h => (h hj).elim
        · exact (hoff i j hj).mono fun _ h _ => h
    filter_upwards [h1] with y hy
    rw [hsum, Finset.sum_eq_single i (fun j _ hj => hy j hj) fun h => (h (Finset.mem_univ i)).elim]
  have h0 : ∀ i, (D.centre.sec w₀ (D.constr.pt i) : E) = 0 := fun i => (hloc i).self_of_nhds.trans (hv0 i)
  obtain ⟨w, hw⟩ := D.exists_sec_eq (v := w₀) fun z hz => by
    obtain ⟨i, rfl⟩ := D.exists_constr_pt hz
    rw [h0 i]; exact Submodule.zero_mem _
  have hw₀s : w₀ ∈ D.centre.sections.smooth := Submodule.sum_mem _ fun i _ => hvs i
  refine ⟨w, D.Eu.mem_smooth_iff.2 fun k => D.mem_level_of_incE (hw ▸ D.centre.sections.mem_smooth_iff.1 hw₀s k),
    fun ε i => ?_⟩
  obtain ⟨c1, c2, c3, c4, c5⟩ := D.chart_facts' i
  have hsec : D.secOf (p + ε • D.etaInc w) = D.secOf p + ε • D.centre.sec w₀ := by
    change D.centre.sec (D.incE (p.2.2 + ε • w)) = _
    rw [map_add, map_smul, map_add, map_smul, hw]; rfl
  have hmd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) (expMap D.L α.u (D.secOf p)) (D.constr.pt i) := by
    by_contra hn
    have h3 : (dAt (D.mapOf p) (D.constr.pt i) : E2 →L[ℝ] E) = 0 := mfderiv_zero_of_not_mdifferentiableAt hn
    obtain ⟨x, hx⟩ := exists_ne (0 : E2)
    exact hx (hinj i (by rw [h3]; rfl))
  have key := dAt_expMap_add (e := e i) (B := B i) c1 c2 c3 α.continuous.continuousAt c4 c5 hmd (h0 i) (by
    filter_upwards [hloc i, he i] with y b1 b2
    rw [← b2]; exact congrArg _ b1) (hB i) ε
  unfold mapOf
  rw [hsec]
  exact key

end GoodData

end Jets

/-! ## 2. Constraints `H'` after a small variation -/

section Linear

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private lemma preservesRay_of_subsingleton [FiniteDimensional ℝ V] {S : Type*} [AddCommGroup S] [Module ℝ S] [FiniteDimensional ℝ S]
    {J : Module.End ℝ V} {j : Module.End ℝ S} {H : Submodule ℝ V} {k k' : Module.End ℝ ↥H} (h0 : H = ⊥) (hk : k * k = -1) (hk' : k' * k' = -1)
    {hj : j * j = -1} {hJ : J * J = -1} {N : (↥H × S) ≃ₗ[ℝ] V} (h : PreservesRay (prodJ_sq hk hj) hJ N) :
    PreservesRay (prodJ_sq hk' hj) hJ N := by
  have h1 : ∀ v : ↥H, v = 0 := fun v => Subtype.ext ((Submodule.mem_bot ℝ).1 (h0 ▸ v.2))
  obtain rfl : k = k' := LinearMap.ext fun v => by rw [h1 v, map_zero, map_zero]
  exact h

/-- A linear map of a plane with `B x = 0` and `B (j x)` a multiple of `c`. -/
private lemma exists_jet {j : Module.End ℝ E2} (hj : j * j = -1) {x : E2} (hx : x ≠ 0) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c : E) : ∃ B : E2 →L[ℝ] E, B x = 0 ∧ ∃ s : ℝ, s ≠ 0 ∧ B (j x) = s • c := by
  have h1 : j x ∉ Submodule.span ℝ {x} := fun h => by
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 h
    have h2 : j (j x) = -x := congrArg (fun T : Module.End ℝ E2 => T x) hj
    rw [← ht, map_smul, ← ht, smul_smul] at h2
    have h3 : (t * t + 1) • x = 0 := by rw [add_smul, h2, one_smul, neg_add_cancel]
    rcases smul_eq_zero.1 h3 with h4 | h4
    · nlinarith [mul_self_nonneg t]
    · exact hx h4
  obtain ⟨f, hf, hf'⟩ := Submodule.exists_le_ker_of_notMem h1
  let f' : E2 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap f
  refine ⟨f'.smulRight c, ?_, f (j x), hf, rfl⟩
  have h2 : f x = 0 := LinearMap.mem_ker.1 (hf' (Submodule.mem_span_singleton_self x))
  change f x • c = 0
  rw [h2, zero_smul]

end Linear

namespace GoodData

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)} (D : GoodData α)
  {J : AlmostComplexStructure E Q}

lemma etaInc_mem_smooth {w : D.Eu 0} (hw : w ∈ D.Eu.smooth) : D.etaInc w ∈ D.ParSp.smooth := by
  refine D.ParSp.mem_smooth_iff.2 fun k => ?_
  obtain ⟨w', rfl⟩ := D.Eu.mem_smooth_iff.1 hw k
  refine ⟨((0, (0, w')) : D.ParSp k), ?_⟩
  rw [parDom_toBase]
  refine Prod.ext rfl ?_
  rw [ScBanach.prod_toBase]
  exact Prod.ext (map_zero _) rfl

/-- **Constraints `H'` exist after a small variation of the parameter.** -/
theorem exists_variation_posConstraints (hJ : IsTame om J) {p : D.ParSp 0} (hp : p ∈ D.orientedSet hJ) :
    ∃ w ∈ D.Eu.smooth, ∀ ε : ℝ, ε ≠ 0 → Nonempty (D.PosConstraints J (p + ε • D.etaInc w)) := by
  have hinj : ∀ i, Injective (dAt (D.mapOf p) (D.constr.pt i) : E2 →L[ℝ] E) := fun i => by
    obtain ⟨N, hN, -⟩ := D.exists_constrIso hJ hp i
    intro x y hxy
    have h1 : N (0, x) = N (0, y) := by rw [hN, hN]; exact congrArg _ hxy
    exact congrArg Prod.snd (N.injective h1)
  -- the variation of the 1-jet at one point
  have key : ∀ i, ∃ B : E2 →L[ℝ] E, ∀ ε : ℝ, ε ≠ 0 →
      ∃ (H : Submodule ℝ E) (hH : ∀ v ∈ H, (J.J (D.mapOf p (D.constr.pt i)) : E →ₗ[ℝ] E) v ∈ H),
      IsCompl (LinearMap.range (((dAt (D.mapOf p) (D.constr.pt i) : E2 →L[ℝ] E) + ε • B : E2 →L[ℝ] E) : E2 →ₗ[ℝ] E)) H ∧
      ∃ N : (↥H × E2) ≃ₗ[ℝ] E, (∀ h x, N (h, x) = (h : E) +
          (((dAt (D.mapOf p) (D.constr.pt i) : E2 →L[ℝ] E) + ε • B : E2 →L[ℝ] E) : E2 →ₗ[ℝ] E) x) ∧
        PreservesRay (prodJ_sq (subJ_sq (almostComplex_sq J (D.mapOf p (D.constr.pt i))) H hH)
          (almostComplex_sq (D.strAt p) (D.constr.pt i))) (almostComplex_sq J (D.mapOf p (D.constr.pt i))) N := fun i => by
    set A : E2 →L[ℝ] E := dAt (D.mapOf p) (D.constr.pt i) with hA
    have hJ2 := almostComplex_sq J (D.mapOf p (D.constr.pt i))
    have hj2 := almostComplex_sq (D.strAt p) (D.constr.pt i)
    obtain ⟨x, hx⟩ := exists_ne (0 : E2)
    have hAx : A x ≠ 0 := fun h => hx (hinj i (h.trans (map_zero A).symm))
    by_cases hdim : finrank ℝ E ≤ 2
    · -- the plane is the whole space
      obtain ⟨N, h1, h2⟩ := D.exists_constrIso hJ hp i
      have h3 : finrank ℝ ↥(D.constr.H i) = 0 := by
        have h := N.finrank_eq
        rw [Module.finrank_prod] at h
        have h4 : finrank ℝ E2 = 2 := by simp
        omega
      have h0 : D.constr.H i = ⊥ := Submodule.finrank_eq_zero.1 h3
      have hv : ∀ v ∈ D.constr.H i, v = 0 := fun v hv => (Submodule.mem_bot ℝ).1 (h0 ▸ hv)
      have hNA : ∀ h x, N (h, x) = (h : E) + A x := fun h x => by
        rw [h1, hv _ h.2, map_zero]; rfl
      have hH : ∀ v ∈ D.constr.H i, (J.J (D.mapOf p (D.constr.pt i)) : E →ₗ[ℝ] E) v ∈ D.constr.H i := fun v h => by
        rw [hv v h, map_zero]; exact Submodule.zero_mem _
      refine ⟨0, fun ε _ => ⟨D.constr.H i, hH, ?_, N, fun h x => ?_, preservesRay_of_subsingleton (hj := hj2) h0 (D.constrJ_sq hJ i) (subJ_sq hJ2 _ hH) h2⟩⟩
      · rw [smul_zero, add_zero, h0]
        refine (eq_top_iff.2 fun v _ => ?_ : LinearMap.range (A : E2 →ₗ[ℝ] E) = ⊤) ▸ isCompl_top_bot
        obtain ⟨⟨h, y⟩, rfl⟩ := N.surjective v
        exact ⟨y, by rw [hNA, hv _ h.2, zero_add]; rfl⟩
      · rw [smul_zero, add_zero]; exact hNA h x
    · obtain ⟨c, hc⟩ : ∃ c, c ∉ Submodule.span ℝ {A x, (J.J (D.mapOf p (D.constr.pt i)) : E →ₗ[ℝ] E) (A x)} := by
        by_contra hn
        push Not at hn
        have h1 : Submodule.span ℝ {A x, (J.J (D.mapOf p (D.constr.pt i)) : E →ₗ[ℝ] E) (A x)} = ⊤ := eq_top_iff.2 fun v _ => hn v
        have h2 := finrank_range_le_card (R := ℝ) ![A x, (J.J (D.mapOf p (D.constr.pt i)) : E →ₗ[ℝ] E) (A x)]
        rw [Set.finrank, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union, h1,
          finrank_top, Fintype.card_fin] at h2
        exact hdim h2
      by_cases hin : A ((D.strAt p).J (D.constr.pt i) x) ∈
          Submodule.span ℝ {A x, (J.J (D.mapOf p (D.constr.pt i)) : E →ₗ[ℝ] E) (A x)}
      · obtain ⟨B, hB0, s, hs, hB⟩ := exists_jet hj2 hx c
        refine ⟨B, fun ε hε => ?_⟩
        have e1 : (A + ε • B) x = A x := by rw [_root_.add_apply, _root_.smul_apply, hB0, smul_zero, add_zero]
        refine exists_posComplement_of_independent hJ2 hj2 (by simp) ((A + ε • B : E2 →L[ℝ] E) : E2 →ₗ[ℝ] E) (x := x) ?_ ?_
        · exact fun h => hAx (e1.symm.trans h)
        · have e2 : (A + ε • B) ((D.strAt p).J (D.constr.pt i) x) = A ((D.strAt p).J (D.constr.pt i) x) + (ε * s) • c := by
            rw [_root_.add_apply, _root_.smul_apply]
            exact congrArg (fun v => _ + ε • v) hB |>.trans (by rw [smul_smul])
          intro h
          have h3 : A ((D.strAt p).J (D.constr.pt i) x) + (ε * s) • c ∈
              Submodule.span ℝ {A x, (J.J (D.mapOf p (D.constr.pt i)) : E →ₗ[ℝ] E) (A x)} := by
            rw [← e2, ← e1]; exact h
          have h4 := (Submodule.add_mem_iff_right _ hin).1 h3
          exact hc ((Submodule.smul_mem_iff _ (mul_ne_zero hε hs)).1 h4)
      · refine ⟨0, fun ε _ => ?_⟩
        rw [smul_zero, add_zero]
        exact exists_posComplement_of_independent hJ2 hj2 (by simp) (A : E2 →ₗ[ℝ] E) (x := x) hAx hin
  choose B hB using key
  obtain ⟨w, hws, hw⟩ := D.exists_variation hinj B
  refine ⟨w, hws, fun ε hε => (D.nonempty_posConstraints_iff J).2 fun i => ?_⟩
  obtain ⟨h1, h2⟩ := hw ε i
  have h3 : D.strAt (p + ε • D.etaInc w) = D.strAt p := by
    change D.family.𝔡.j (p.2.1 + ε • (0 : D.family.𝔡.E)) = _
    rw [smul_zero, add_zero]; rfl
  rw [h2, h1, h3]
  exact hB i ε hε

end GoodData

/-! ## 3. Orientations which agree near a point -/

section Continuity

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P} {f : X → Y}

/-- **Two orientations of a section which agree at points arbitrarily near to `x` agree at `x`.** -/
theorem orientation_eq_of_near (hX : PX.IsTame) (hb : PX.AdmitsBumpFunctions) (hf : B.IsScFredholmSectionTame f)
    {o o' : ∀ y (hy : y ∈ PX.smoothSet), Orx f hf.toIsScFredholmSection y hy} (h : P1onIsSectionOr hf o) (h' : P1onIsSectionOr hf o')
    {x : X} (hx : x ∈ PX.smoothSet) (hn : ∀ V : Set X, IsOpen V → x ∈ V → ∃ y ∈ V, ∃ hy : y ∈ PX.smoothSet, o y hy = o' y hy) :
    o x hx = o' x hx := by
  have c := (p1on_isSectionOr_iff hX hb hf o).1 h
  have c' := (p1on_isSectionOr_iff hX hb hf o').1 h'
  obtain ⟨V, hVo, hxV, -, hpath⟩ := exists_nhds_scPath_of_isOpen B isOpen_univ (mem_univ x)
  obtain ⟨y, hyV, hy, e⟩ := hn V hVo hxV
  obtain ⟨γ, hγ, e₀, e₁, -⟩ := hpath y hyV x hxV hy hx
  rw [← c.2 γ hγ (fun _ _ => mem_univ _) e₀ e₁ hy hx, ← c'.2 γ hγ (fun _ _ => mem_univ _) e₀ e₁ hy hx, e]

/-- **Points on a line in a chart.**  Let the smooth point `x` lie in an open set `S` of the chart, and let `v` be a smooth vector.  In every
neighbourhood `V` of `x` there is a smooth point whose image in the chart is `φ(x) + ε v` with `ε ≠ 0`. -/
theorem exists_near_on_line {c : StrongBundleChart PX P} (S : Set (c.φ.model.E 0)) (hSo : IsOpen S) (hSO : S ⊆ c.φ.model.O)
    {x : X} (hx : x ∈ c.φ.source) (hxs : x ∈ PX.smoothSet) (hxS : c.φ x ∈ S) {v : c.φ.model.E 0} (hv : v ∈ c.φ.model.E.smooth)
    {V : Set X} (hV : IsOpen V) (hxV : x ∈ V) :
    ∃ y ∈ V, y ∈ c.φ.source ∧ y ∈ PX.smoothSet ∧ c.φ y ∈ S ∧ ∃ ε : ℝ, ε ≠ 0 ∧ c.φ y = c.φ x + ε • v := by
  have hcs : ContinuousAt c.φ.symm (c.φ x) := by
    have h1 : ContinuousWithinAt c.φ.symm c.φ.model.O (c.φ x) := c.φ.continuousOn_invFun _ (hSO hxS)
    exact h1.continuousAt (mem_of_superset (hSo.mem_nhds hxS) hSO)
  have e₀ : c.φ.symm (c.φ x) = x := c.φ.symm_apply_apply hx
  have h1 : c.φ.symm ⁻¹' V ∩ S ∈ 𝓝 (c.φ x) := inter_mem (hcs.preimage_mem_nhds (by rw [e₀]; exact hV.mem_nhds hxV)) (hSo.mem_nhds hxS)
  have h2 : Tendsto (fun ε : ℝ => c.φ x + ε • v) (𝓝[≠] 0) (𝓝 (c.φ x)) := by
    have h3 : Continuous fun ε : ℝ => c.φ x + ε • v := by fun_prop
    have h4 := h3.tendsto 0
    simp only [zero_smul, add_zero] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  obtain ⟨ε, ⟨h5, h6⟩, h7⟩ := ((h2.eventually h1).and self_mem_nhdsWithin).exists
  have e₁ : c.φ (c.φ.symm (c.φ x + ε • v)) = c.φ x + ε • v := c.φ.apply_symm_apply (hSO h6)
  have h8 : c.φ.symm (c.φ x + ε • v) ∈ c.φ.source := c.φ.symm_mapsTo (hSO h6)
  refine ⟨_, h5, h8, (MPolyfold.mem_smoothSet_iff c.isChart h8).2 ?_, by rw [e₁]; exact h6, ε, h7, e₁⟩
  rw [e₁]
  exact Submodule.add_mem _ ((MPolyfold.mem_smoothSet_iff c.isChart hx).1 hxs) (Submodule.smul_mem _ _ hv)

end Continuity

/-! ## 4. The operators `L_q` and `D_w` belong to the class -/

namespace GoodData

section Class

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)} (D : GoodData α)
  {J : AlmostComplexStructure E Q} [IsEmpty α.dom.nodes] {β : ℝ → ℝ} (hβ : IsCutoff β) (hU : D.IsShort J) (hR : D.IsWithinExpRadius)
  {z : D.ParSp 1} (hz : D.ParSp.toBase 1 z ∈ D.fillDom) (hs : D.ParSp.toBase 1 z ∈ D.ParSp.smooth)
  {A' : HolAtlas (E := E) (X := D.domAt (D.ParSp.toBase 1 z)) (D.mapOf (D.ParSp.toBase 1 z))} (h' : IsCentre A' δ)

/-- **The operator `L_q` of (5.90) and (5.91) belongs to the class**, read in the chart as `Θ_q⁻¹ ∘ L_q ∘ Φ~_q`. -/
theorem linearizedAt_mem_crClass :
    D.thetaOpInv hU hR hz hs h' 0 ∘L D.linearizedAt hU hR hz hs h' ∘L D.tangentChange hU hR hz hs h' ∈ D.crClass hβ hU z := by
  have h := IsCompactOperator.neg (D.isCompactOperator_scDeriv_sub hU hR hβ hz hs h')
  rwa [← FunLike.coe_neg, neg_sub] at h

/-- **The linearized Cauchy–Riemann operator `D_w`, extended by `0` on the deformations, belongs to the class**, read in the chart as
`Θ_q⁻¹ ∘ D_w ∘ D₂exp(η₀)`. -/
theorem linearizedCR_mem_crClass :
    D.thetaOpInv hU hR hz hs h' 0 ∘L (linearizedCR (X := D.domAt (D.ParSp.toBase 1 z)) J D.L h'.smooth).op h' 0 ∘L
      ContinuousLinearMap.snd ℝ _ _ ∘L D.tangentChange hU hR hz hs h' ∈ D.crClass hβ hU z := by
  have h := IsCompactOperator.neg (D.isCompactOperator_scDeriv_sub_linearizedCR hU hR hβ hz hs h')
  rwa [← FunLike.coe_neg, neg_sub] at h

end Class

end GoodData

/-! ## 5. The memoir's values determine the orientation -/

section TypeOrientation

open GoodData GoodData.UniformizingDomain

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {J : AlmostComplexStructure E Q}
  (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (g : ℤ) (c : Module.Dual ℝ (DeRhamH2 E Q))
  {TD : (goodUniformizers om m δ).TransitionData}
  {hB : (goodUniformizers om m δ).HasClassUniformizers}
  (hm : @MetrizableSpace (stableMaps om m δ).OrbitSpace
    ((basicOf (goodUniformizers om m δ) TD).natTop hB))
  {κ : Type} (A : κ → LiftedChart om m δ J)
  (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
  (hs : LiftedTransitionsSmooth TD A) (hJ : IsTame om J)
  (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) [Nontrivial E]

/-- **The continuous orientations of `∂̄_J` which are preserved by the morphisms** (Definitions 6.6.16 and 12.5.4 of the polyfold theory). -/
def IsInvariantOrientation (o : ∀ x (hx : x ∈ (typeModel h0 h1 g c hm A hcov hs).X.PObj.smoothSet),
    Orx (typeDbar h0 h1 g c hm A hcov hs) (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest).2 x hx) : Prop :=
  P1onIsSectionOr (isFredholmTame_typeDbar h0 h1 g c hm A hcov hs hest) o ∧
    (typeModel h0 h1 g c hm A hcov hs).E.IsOrInvariant (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest)
      (admitsBump_typeModel h0 h1 g c hm A hcov hs).hasScPlusSectionsThrough o

variable (hTD : ∀ (Ψ Ψ' : (goodUniformizers om m δ).Unif) (h : Ψ.1.Trans Ψ'.1),
    ∃ V, TransGerm (goodUniformizers om m δ) (goodCS om m δ) Ψ Ψ' h V (TD.map Ψ Ψ' h))
  (hA : CoversSmoothPart hJ A)

theorem typeOrientation_isInvariantOrientation :
    IsInvariantOrientation h0 h1 g c hm A hcov hs hest (typeOrientation h0 h1 g c hm A hcov hs hJ hTD hA hest).o := by
  have h := (ComplexAtlas.existsUnique_orientation (typeCRRep h0 h1 g c hm A hcov hs hest) (isTame_typeModel h0 h1 g c hm A hcov hs)
      (admitsBump_typeModel h0 h1 g c hm A hcov hs) (isFredholmTame_typeDbar h0 h1 g c hm A hcov hs hest)
      (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest) (isThin_typeSmoothPart h0 h1 g c hm A hcov hs)
      (typeAtlas h0 h1 g c hm A hcov hs hJ hTD hA hest)).choose_spec.1
  exact ⟨h.1, h.2.1⟩

include hest in
/-- **The points with constraints are dense** in the part of the chart over the surfaces without nodes. -/
theorem exists_hasConstraints_near (i : OrientedIndex h0 h1 g c hm A) {x : (typeModel h0 h1 g c hm A hcov hs).Obj}
    (hx : x ∈ (typeModelChart h0 h1 g c hm A hcov hs i.1).φ.source)
    (hxs : x ∈ (typeModel h0 h1 g c hm A hcov hs).X.PObj.smoothSet)
    (hS : (typeModelChart h0 h1 g c hm A hcov hs i.1).φ x ∈ typeOrientedSet h0 h1 g c hm A i.1 hJ)
    {V : Set (typeModel h0 h1 g c hm A hcov hs).Obj} (hV : IsOpen V) (hxV : x ∈ V) :
    ∃ y ∈ V, ∃ (hy : y ∈ (typeModelChart h0 h1 g c hm A hcov hs i.1).φ.source)
      (hys : y ∈ (typeModel h0 h1 g c hm A hcov hs).X.PObj.smoothSet),
      (typeModelChart h0 h1 g c hm A hcov hs i.1).φ y ∈ typeOrientedSet h0 h1 g c hm A i.1 hJ ∧
        HasConstraints h0 h1 g c hm A hcov hs i hy hys := by
  obtain ⟨w, hw, hc⟩ := (A i.1.1).D.exists_variation_posConstraints hJ (typeParam_mem h0 h1 g c hm A hcov hs hJ i hx hxs hS)
  let F := typeComplexField h0 h1 g c hm A hcov hs i.1 hJ (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest).2.isScSmooth
  have hv : (A i.1.1).D.etaInc w ∈ (A i.1.1).D.ParSp.smooth := (A i.1.1).D.etaInc_mem_smooth hw
  obtain ⟨y, hyV, hy, hys, hyS, ε, hε, e⟩ := exists_near_on_line (c := typeModelChart h0 h1 g c hm A hcov hs i.1)
    (typeOrientedSet h0 h1 g c hm A i.1 hJ) F.isOpen F.subset_O hx hxs hS (v := (A i.1.1).D.etaInc w) hv hV hxV
  refine ⟨y, hyV, hy, hys, hyS, ?_⟩
  have h2 := hc ε hε
  have h3 : (A i.1.1).D.ParSp.toBase 1 (typeParam h0 h1 g c hm A hcov hs i hy hys) =
      (A i.1.1).D.ParSp.toBase 1 (typeParam h0 h1 g c hm A hcov hs i hx hxs) + ε • (A i.1.1).D.etaInc w := by
    rw [toBase_typeParam, toBase_typeParam]; exact e
  unfold HasConstraints
  rw [h3]
  exact h2

/-- **The orientation is determined by the memoir's values**: a continuous orientation of `∂̄_J` which is preserved by the morphisms and
which is `o_{L_q}` at the maps on surfaces without nodes is `typeOrientation`. -/
theorem eq_typeOrientation_of_memoir {o : ∀ x (hx : x ∈ (typeModel h0 h1 g c hm A hcov hs).X.PObj.smoothSet),
      Orx (typeDbar h0 h1 g c hm A hcov hs) (isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest).2 x hx}
    (ho : IsInvariantOrientation h0 h1 g c hm A hcov hs hest o) (hM : IsMemoirOrientation h0 h1 g c hm A hcov hs hJ hest o) :
    o = (typeOrientation h0 h1 g c hm A hcov hs hJ hTD hA hest).o := by
  refine eq_typeOrientation h0 h1 g c hm A hcov hs hJ hTD hA hest ho.1 ho.2 fun i x hx hxs hS => ?_
  have e : o x hxs = (typeOrientation h0 h1 g c hm A hcov hs hJ hTD hA hest).o x hxs :=
    orientation_eq_of_near (isTame_typeModel h0 h1 g c hm A hcov hs) (admitsBump_typeModel h0 h1 g c hm A hcov hs)
      (isFredholmTame_typeDbar h0 h1 g c hm A hcov hs hest) ho.1
      (typeOrientation_isInvariantOrientation h0 h1 g c hm A hcov hs hJ hest hTD hA).1 hxs fun V hV hxV => by
        obtain ⟨y, hyV, hy, hys, hyS, hne⟩ := exists_hasConstraints_near h0 h1 g c hm A hcov hs hJ hest i hx hxs hS hV hxV
        exact ⟨y, hyV, hys, hM.eq_at h0 h1 g c hm A hcov hs hJ hest hy hys hTD hA hyS hne⟩
  have h := typeOrientation_isComplexAt h0 h1 g c hm A hcov hs hJ hTD hA hest i x hx hxs hS
  unfold ComplexField.IsComplexAt at h ⊢
  rw [e]
  exact h

end TypeOrientation

/-! ## 6. The orientation of Theorem 1.12 -/

section Gromov

open GoodData GoodData.UniformizingDomain

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] [CompactSpace Q] [Nontrivial E]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {J : AlmostComplexStructure E Q} (hJ : IsCompatible om J)
  (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (g : ℤ) (c : Module.Dual ℝ (DeRhamH2 E Q))
  (D : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ)) {κ : Type} (A : κ → LiftedChart om m δ J)
  (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
  (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) (hA : CoversSmoothPart hJ.isTame A)

/-- The orientation of Theorem 1.12 is continuous and preserved by the morphisms. -/
theorem gwOrientation_isInvariantOrientation :
    IsInvariantOrientation h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest
      (gwOrientation hJ h0 h1 g c D A hcov hest hA).o :=
  typeOrientation_isInvariantOrientation h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hJ.isTame hest _ hA

/-- **Uniqueness.**  A continuous orientation of `∂̄_J` which is preserved by the morphisms and which is `o_{L_q}` at the smooth maps on
surfaces without nodes is the orientation of Theorem 1.12. -/
theorem eq_gwOrientation_of_memoir
    {o : ∀ x (hx : x ∈ (typeModel h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)).X.PObj.smoothSet),
      Orx (typeDbar h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A))
        (isFredholmFunctor_typeDbar h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest).2 x hx}
    (ho : IsInvariantOrientation h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest o)
    (hM : IsMemoirOrientation h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hJ.isTame hest o) :
    o = (gwOrientation hJ h0 h1 g c D A hcov hest hA).o :=
  eq_typeOrientation_of_memoir h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hJ.isTame hest _ hA ho hM

/-- **The orientation of Theorem 1.12 is the orientation of Appendix 5.11.**  An orientation `o` of `∂̄_J` is the orientation of
Theorem 1.12 if and only if it is continuous, preserved by the morphisms, and equal to `o_{L_q}` at the smooth maps on surfaces without
nodes. -/
theorem isMemoirOrientation_iff_eq_gwOrientation
    (o : ∀ x (hx : x ∈ (typeModel h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)).X.PObj.smoothSet),
      Orx (typeDbar h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A))
        (isFredholmFunctor_typeDbar h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest).2 x hx) :
    (IsInvariantOrientation h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest o ∧
      IsMemoirOrientation h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hJ.isTame hest o) ↔
      o = (gwOrientation hJ h0 h1 g c D A hcov hest hA).o := by
  refine ⟨fun h => eq_gwOrientation_of_memoir hJ h0 h1 g c D A hcov hest hA h.1 h.2, ?_⟩
  rintro rfl
  exact ⟨gwOrientation_isInvariantOrientation hJ h0 h1 g c D A hcov hest hA, gwOrientation_eq_memoirOr hJ h0 h1 g c D A hcov hest hA⟩

end Gromov

end GWMemoir.General
