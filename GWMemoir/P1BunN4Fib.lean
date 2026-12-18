import GWMemoir.P1BunN3
import GWMemoir.NTBundleG1

/-!
# The filled section `f′` of a tree chart lies in the fibre over the core, and the condition
(2) of a filler

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4 (the filled version
(4.4)–(4.6), (4.18), Proposition 4.15, pp. 101–118), read through the 2021 book, Definition
3.1.4 (fillers), for genus `0`, `Q = ℙ¹ = S²`, `J = jStd`, on a chart `C : NTChart T c` on a
tree of round spheres, the forms family `ρ_a = p1b3Fam C` of `GWMemoir.P1BunN3Fam` and the
filled section `f′ = ntFillG C hcap e` of `GWMemoir.NTFillG`.

## `Θ` is read off from the hat anti-gluing

At a node pair, `⊕̂_a Θ_a ξ = 0` and `⊖̂_a Θ_a ξ = ⊖̂_a ξ`; where `⊕̂` and `⊖̂` both vanish so does
the pair (`β_a² + (1 − β_a)² > 0`).  So `Θ_a ξ = 0` as soon as `⊖̂_a ξ = 0` on the whole line in
every coordinate (**`p1b4_thL_eq_zero`**, **`p1b4_idxTh_eq_zero`**), and conversely
(`p1b4_anti_of_idxTh`).

## The anti-glued equation off the core

**`p1b4_fillG_anti_univ`**: on the domain of the patching, for `aⱼ ≠ 0` and `R(aⱼ) ≥ 4`,

  `⊖̂_{aⱼ}(Q₂ⱼ f′(a, x)) + ⊖̂_{aⱼ}(K₂ⱼ x + D eⱼ) = ∂̄₀ ⊖_{aⱼ}(R₂ⱼ x)`  on `ℝ × S¹`,

for every `x` (`GWMemoir.nt_fillG_anti_core_univ` is the case `π_a x = x`, where the right side
is `0`).  When `D eⱼ` is carried by `s ≤ s₀ + 1` on the necks of `j` (`NTDeNear C e 1`), the
term `⊖̂_{aⱼ}(K₂ⱼ x + D eⱼ)` is `0` on the whole line (`p1b4_K_anti`).

## Results

For `e` with `NTDeNear C e 1` (e.g. `e = 0`, `GWMemoir.ntDeNear_zero`) and `NTCapBall`:

* **`p1b4_inFib`**: `P1B3InFib C hcap e r` for every `r ≤ ntIdxRad` — over the core the filled
  section lies in the fibre `ρ_a(F_c)` ((1) of Definition 3.1.4);
* **`p1b4_fixed`**: the field `fixed` of `P1B3Inputs` — a point `y` of the domain of the base
  retraction with `ρ_{y₁} f′(y) = f′(y)` lies in the core ((2) of Definition 3.1.4): there
  `∂̄₀ ⊖_{aⱼ}(R₂ⱼ y₂) = 0`, and Proposition 4.15 centred at `R/2`
  (`GWMemoir.ntSmGlKE_anti_centre`) gives that the anti-gluing part of `Φ_{aⱼ}` vanishes on the
  node pairs of `y₂`;
* `P1B4Inputs`: the fields `filler` and `coord` of `P1B3Inputs` (`P1B4Inputs.toP1B3`);
  `p1b4_taut_inputs`: they can be met;
* **`p1b4_tree_isScFredholmSectionTame`**, **`p1b4_sphTree2`**, **`p1b4_chain3`**: the
  statements of `GWMemoir.P1BunN3` with `P1B3InFib` and the field `fixed` discharged, under
  `NTDeNear C e 1`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter Metric MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength glTwist isCutoff_stdCutoff Van van_add van_neg shH reflH mulHL)

/-! ## 1. `Θ` from the hat anti-gluing, at a node pair of any nodal surface -/

section Blocks

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {mX : ℕ} {Xs : NodalSurface mX} {q : Q} {A : SectionAtlas (E := E) Xs (fun _ => q)}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β)
  {R ϑ : ℝ} {jx jy : Fin A.nn}

/-- **`Θ_a ξ = 0` when the hat anti-gluing of `ξ` vanishes on the whole line**: `⊕̂_a Θ_a ξ = 0`
and `⊖̂_a Θ_a ξ = ⊖̂_a ξ`, so both vanish, and with them the node pair of `Θ_a ξ`. -/
theorem p1b4_thL_eq_zero (hxy : jx ≠ jy) (y : (fibreBlocks A δ h0 hmono) 0)
    (h : ∀ k, Van univ (valCLM (2 + 0) (Neck.δ_nonneg δ h0 hmono 0)
      (ntAnti δ h0 hmono hβ R ϑ jx jy 0 k y))) :
    ntThL δ h0 hmono hβ R ϑ jx jy 0 y = 0 := by
  set z := ntThL δ h0 hmono hβ R ϑ jx jy 0 y with hz
  have hk : ∀ k, ntGP δ h0 hmono jx 0 k z = 0 ∧ ntGN δ h0 hmono R ϑ jy 0 k z = 0 := fun k => by
    have h1 : Van univ (valCLM (2 + 0) (Neck.δ_nonneg δ h0 hmono 0)
        (ntHat δ h0 hmono hβ R ϑ jx jy 0 k z)) := by
      rw [ntSmGlHat_theta hxy y k, map_zero]
      exact Neck.van_zero _
    have h2 : Van univ (valCLM (2 + 0) (Neck.δ_nonneg δ h0 hmono 0)
        (ntAnti δ h0 hmono hβ R ϑ jx jy 0 k z)) := by
      rw [ntSmGlAnti_theta hxy y k]
      exact h k
    obtain ⟨hu, hw⟩ := ntg1_van_pair (δ := δ) (h0 := h0) (hmono := hmono) (R := R) hβ
      (u := ntGP δ h0 hmono jx 0 k z) (w := ntGN δ h0 hmono R ϑ jy 0 k z) h1 h2
    exact ⟨Neck.eq_zero_of_van_univ hu, Neck.eq_zero_of_van_univ hw⟩
  refine Prod.ext (ntThL_fst y) (funext fun ok => ?_)
  obtain ⟨o, k⟩ := ok
  by_cases hx : o = jx
  · subst hx
    have h1 : shH (-A.s0 o) 0 (z.2 (o, k)) = 0 := (hk k).1
    exact ntg1_shH_inj h1
  · by_cases hy : o = jy
    · subst hy
      have h1 : -(reflH (R + A.s0 o) ϑ (z.2 (o, k))) = 0 := (hk k).2
      exact ntg1_reflH_inj (neg_eq_zero.1 h1)
    · exact ntThL_other hx hy y k

end Blocks

/-! ## 2. On a tree chart -/

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

local notation "VV" => Fin T.k → ℂ
local notation "EU" => ntEuSc C
local notation "SC" => sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)
local notation "FC" => fibreSc jStd C.A C.δ C.h0 C.hmono (ntRegFD C)
local notation "vl" => valCLM (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)

set_option quotPrecheck false in
local notation "TT" j => (ntFiMod C j).M.T
set_option quotPrecheck false in
local notation "PN" j => T.ntSmNodeAt jStd C.G C.δ C.h0 C.hmono C.hA C.hG C.hδ0 C.hδ j

section Theta

/-- **`Θ⁽ʲ⁾_b z = 0` when `⊖̂_b z = 0` on the whole line** in every coordinate. -/
theorem p1b4_idxTh_eq_zero (j : Fin T.k) (b : ℂ) (z : (FC) 0)
    (h : ∀ k, Van univ (vl (ntAnti C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength b) (glTwist b)
      (ntNodeX C.A j) (ntNodeY C.A j) 0 k z.1))) :
    ntIdxTh C j b z = 0 := by
  by_cases hs : ntSmSmall (PN j) b
  · apply Subtype.ext
    rw [ntIdxTh_val C j hs]
    exact p1b4_thL_eq_zero isCutoff_stdCutoff (ntNodeX_ne_ntNodeY C.A j) z.1 h
  · unfold ntIdxTh
    rw [dif_neg hs]
    rfl

/-- **Conversely, `⊖̂_b z = 0` when `Θ⁽ʲ⁾_b z = 0`**, for `0 < |b| < r⁽ʲ⁾`. -/
theorem p1b4_anti_of_idxTh (j : Fin T.k) {b : ℂ} (hb : b ≠ 0) (hb0 : ‖b‖ < (ntFiMod C j).r)
    (z : (FC) 0) (h : ntIdxTh C j b z = 0) (k : Fin (finrank ℝ E2)) :
    ntAnti C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength b) (glTwist b)
      (ntNodeX C.A j) (ntNodeY C.A j) 0 k z.1 = 0 := by
  have hs : ntSmSmall (PN j) b := ⟨hb, hb0⟩
  have e := ntIdxTh_val C j hs z
  rw [h] at e
  rw [← ntSmGlAnti_theta (ntNodeX_ne_ntNodeY C.A j) z.1 k, ← e]
  exact map_zero _

end Theta

/-! ## 3. The anti-glued equation off the core -/

section Anti

variable (hcap : NTNodeDiscs c)

set_option quotPrecheck false in
local notation "WW" => {x : (ntEuSc C) 0 | ‖x‖ < ntPtdRad C hcap}

/-- **The anti-glued part of `f′` at the node `j`, at every point of the domain**: under
`NTCapBall`, for `aⱼ ≠ 0` and `R(aⱼ) ≥ 4`, almost everywhere on `ℝ × S¹`,

  `⊖̂_{aⱼ}(Q₂ⱼ f′(a, x)) + ⊖̂_{aⱼ}(K₂ⱼ x + D eⱼ) − ∂̄₀ ⊖_{aⱼ}(R₂ⱼ x) = 0`. -/
theorem p1b4_fillG_anti_univ (hb : NTCapBall C (ntPtdRad C hcap)) (e : Fin T.k → SC 0)
    (j : Fin T.k) {p : (parDom VV EU) 0} (hp : p ∈ ppDom VV EU (ntA0 C) WW)
    (ha : p.1 j ≠ 0) (hR : 4 ≤ glLength (p.1 j)) (k : Fin (finrank ℝ E2)) :
    Van univ (vl
      (ntAnti C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength (p.1 j)) (glTwist (p.1 j))
          (ntNodeX C.A j) (ntNodeY C.A j) 0 k (ntRegQ₂ C j 0 (ntFillG C hcap e p)).1 +
        ntAnti C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength (p.1 j)) (glTwist (p.1 j))
          (ntNodeX C.A j) (ntNodeY C.A j) 0 k
          ((ntPtdK₂j C j).toScOperator 0 p.2 + (TT j) 0 0 (e j)).1 -
        ntSmGlDbarAnti C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength (p.1 j))
          (glTwist (p.1 j)) (ntNodeX C.A j) (ntNodeY C.A j) 0 (jStd.J (pt 2 : S2)) k
          (ntFiDn C j 0 p.2).1)) := by
  have ha0 : ‖p.1 j‖ < (ntFiMod C j).r :=
    ((norm_le_pi_norm p.1 j).trans_lt hp.1).trans_le (ntA0_le C j)
  have h1 := nt_node_anti_univ C j ha ha0 hR (e j + ntFiDn C j 0 p.2) k
  have h2 := nt_node_anti_univ C j ha ha0 hR (e j) k
  have hth := (ntThJ_hat_anti C j ha ha0 ((TT j) (p.1 j) 0 (e j)) k).2
  have h5 : (TT j) (p.1 j) 0 (e j + ntFiDn C j 0 p.2) =
      (ntRegQ₂ C j 0 (ntFillG C hcap e p) + ((ntPtdK₂j C j).toScOperator 0 p.2 +
        (TT j) 0 0 (e j))) + ntThJ C j (p.1 j, (TT j) (p.1 j) 0 (e j)) := by
    rw [← add_assoc, ← ntFillG_I2 C hcap hb e j hp, sub_add_cancel]
  have hc' : ntSmGlDbarAnti C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength (p.1 j))
      (glTwist (p.1 j)) (ntNodeX C.A j) (ntNodeY C.A j) 0 (jStd.J (pt 2 : S2)) k
      (e j + ntFiDn C j 0 p.2).1 =
      ntSmGlDbarAnti C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength (p.1 j))
        (glTwist (p.1 j)) (ntNodeX C.A j) (ntNodeY C.A j) 0 (jStd.J (pt 2 : S2)) k (e j).1 +
      ntSmGlDbarAnti C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength (p.1 j))
        (glTwist (p.1 j)) (ntNodeX C.A j) (ntNodeY C.A j) 0 (jStd.J (pt 2 : S2)) k
        (ntFiDn C j 0 p.2).1 := by
    rw [ntSC_val_add, map_add]
  rw [hc', h5, ntFiMod_val_add C j, map_add, hth, ntFiMod_val_add C j, map_add] at h1
  have h3 := van_add h1 (van_neg h2)
  rwa [← map_neg, ← map_add, show ∀ x y z w v : H (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0),
    x + y + z - (w + v) + -(z - w) = x + y - v from fun _ _ _ _ _ => by abel] at h3

/-- **`⊖̂_{aⱼ}(K₂ⱼ x + D eⱼ) = 0` on the whole line** when `D eⱼ` is carried by `s ≤ s₀ + 1` on
the necks of `j` and `R(aⱼ) ≥ 4`. -/
theorem p1b4_K_anti {e : Fin T.k → SC 0} (hDe : NTDeNear C e 1) (j : Fin T.k) (x : EU 0)
    {b : ℂ} (hR : 4 ≤ glLength b) (k : Fin (finrank ℝ E2)) :
    Van univ (vl (ntAnti C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength b) (glTwist b)
      (ntNodeX C.A j) (ntNodeY C.A j) 0 k
      ((ntPtdK₂j C j).toScOperator 0 x + (TT j) 0 0 (e j)).1)) := by
  have hR2 : (1 : ℝ) + 1 ≤ glLength b / 2 := by linarith
  refine (ntg1_hat_anti_of_near C.δ C.h0 C.hmono (glLength b) (glTwist b) (ntNodeX C.A j)
    (ntNodeY C.A j) hR2 _ k ?_ ?_).2
  · rw [ntg1_K_neck]; exact (hDe j k).1
  · rw [ntg1_K_neck]; exact (hDe j k).2

end Anti

/-! ## 4. The fibre over the core, and the condition (2) of a filler -/

section Fib

variable (hcap : NTNodeDiscs c)

set_option quotPrecheck false in
local notation "WW" => {x : (ntEuSc C) 0 | ‖x‖ < ntPtdRad C hcap}

/-- `R(aⱼ) ≥ 6` for `0 < |aⱼ|`, `‖a‖ < a₁`. -/
lemma p1b4_len {a : VV} (hpa : ‖a‖ < ntSpA1 C) {j : Fin T.k} (hj : a j ≠ 0) :
    4 ≤ glLength (a j) := by
  have := ntSpA1_len C hj (ntSp_coord C hpa j)
  have := ntSpSig_nonneg C
  linarith

/-- **Over the core the filled section lies in the fibre** ((1) of Definition 3.1.4): under
`NTCapBall` and `NTDeNear C e 1`, for every `r ≤ ntIdxRad`, at every point of `O` and every node
with `aⱼ ≠ 0`, the node reading of `f′(a, η)` has `Θ⁽ʲ⁾_{aⱼ}`-part `0`. -/
theorem p1b4_inFib (hb : NTCapBall C (ntPtdRad C hcap)) {e : Fin T.k → SC 0}
    (hDe : NTDeNear C e 1) {r : ℝ} (hrR : r ≤ ntIdxRad C hcap) : P1B3InFib C hcap e r := by
  intro x hx j hj
  obtain ⟨⟨hxV, hxP⟩, hxr⟩ := hx
  have hxV' : ‖x.1‖ < p1b3A C := hxV
  have hpa : ‖x.1‖ < ntSpA1 C := hxV'.trans_le (min_le_left _ _)
  have hxr' : ‖x.2‖ < r := hxr
  have hp : x ∈ ppDom VV EU (ntA0 C) WW :=
    ⟨(hxV'.trans_le (min_le_right _ _) : ‖x.1‖ < ntA0 C),
      (hxr'.trans_le hrR).trans_le (ntIdxRad_le C hcap)⟩
  have hR := p1b4_len C hpa hj
  refine p1b4_idxTh_eq_zero C j _ _ fun k => ?_
  have h1 := nt_fillG_anti_core_univ C hcap hb e j hp hpa hxP hj hR k
  have h2 := p1b4_K_anti C hDe j x.2 hR k
  have h3 := ntg1_van_sub h1 h2
  rwa [← map_sub, add_sub_cancel_right] at h3

/-- `IsCxMat` for `jStd` at `e₂`. -/
lemma p1b4_cx : IsCxMat (Jm (jStd.J (pt 2 : S2))) := by
  have := isCxMat_Jc (jStd.sq (pt 2 : S2)) (b := 1) (by norm_num)
  simp only [one_mul] at this
  exact this

/-- **The anti-gluing part of `Φ_{aⱼ}` on the node pairs of `x` vanishes when
`∂̄₀ ⊖_{aⱼ}(R₂ⱼ x) = 0`** (Proposition 4.15 centred at `R/2`, `ntSmGlKE_anti_centre`). -/
theorem p1b4_phi_eq_zero {a : ℂ} (ha : a ≠ 0) (h2 : ‖a‖ < 1 / 2) (j : Fin T.k) (x : EU 0)
    (hD : ∀ k, ntSmGlDbarAnti C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength a) (glTwist a)
      (ntNodeX C.A j) (ntNodeY C.A j) 0 (jStd.J (pt 2 : S2)) k (ntFiDn C j 0 x).1 = 0)
    (l : Fin (finrank ℝ E2)) :
    (Neck.Phi C.δ C.h0 C.hmono isCutoff_stdCutoff (Neck.two_le_glLength ha h2) (glTwist a) 0
      (ntPairE C.δ C.h0 C.hmono (ntNodeX C.A j) (ntNodeY C.A j) 0 l x.1)).2 = 0 := by
  obtain ⟨K, -, hest⟩ := ntSmGlKE_anti_centre (A := C.A) C.δ C.h0 C.hmono isCutoff_stdCutoff 0
    (jStd.J (pt 2 : S2)) (p1b4_cx) C.hδ0 (C.hδ 0)
  have hX := hest (glLength a) (glTwist a) (ntNodeX C.A j) (ntNodeY C.A j) (ntFiDn C j 0 x).1
  have e0 : (fun k => shH (-(glLength a / 2)) 0 (ntSmGlDbarAnti C.δ C.h0 C.hmono
      isCutoff_stdCutoff (glLength a) (glTwist a) (ntNodeX C.A j) (ntNodeY C.A j) 0
      (jStd.J (pt 2 : S2)) k (ntFiDn C j 0 x).1)) = 0 :=
    funext fun k => by rw [hD k, map_zero]; rfl
  rw [e0, norm_zero, mul_zero] at hX
  have hX0 := norm_le_zero_iff.1 hX
  have hC : ntWC C.δ C.h0 C.hmono (glLength a) (glTwist a) (ntNodeX C.A j) (ntNodeY C.A j) 0 l
      (ntFiDn C j 0 x).1 = 0 := congrFun (congrArg Prod.fst hX0) l
  have hW : ntSmGlAntiW C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength a) (glTwist a)
      (ntNodeX C.A j) (ntNodeY C.A j) 0 l (ntFiDn C j 0 x).1 = 0 := by
    have e := congrFun (congrArg Prod.snd hX0) l
    exact ntg1_shH_inj (inclH_injective _ _ _ _ (e.trans (map_zero _).symm))
  rw [← ntPairE_ntFiDn]
  refine Prod.ext ?_ ?_
  · rw [← ntWC_eq_phi C.δ C.h0 C.hmono isCutoff_stdCutoff, hC]; rfl
  · rw [← ntSmGlAntiW_eq_phi C.δ C.h0 C.hmono isCutoff_stdCutoff, hW]; rfl

/-- **The condition (2) of a filler for `f′`**: under `NTCapBall` and `NTDeNear C e 1`, a point
`y` of the domain of the base retraction at which `ρ_{y₁} f′(y) = f′(y)` lies in the core,
`π_{y₁} y₂ = y₂`. -/
theorem p1b4_fixed (hb : NTCapBall C (ntPtdRad C hcap)) {e : Fin T.k → SC 0}
    (hDe : NTDeNear C e 1) {r : ℝ} (hrR : r ≤ ntIdxRad C hcap) :
    ∀ y ∈ (p1b3DB C hcap hrR).r.U, (p1b3Fam C).P y.1 0 (ntFillG C hcap e y) =
      ntFillG C hcap e y → (p1b3Spl C).proj y.1 y.2 = y.2 := by
  intro y hy hρ
  have hy' : y ∈ p1b3U (p1b3Spl C) r (ntIdxRad C hcap) := hy
  obtain ⟨hyV, -, hyr⟩ := hy'
  have hyV' : ‖y.1‖ < p1b3A C := hyV
  have hpa : ‖y.1‖ < ntSpA1 C := hyV'.trans_le (min_le_left _ _)
  have hp : y ∈ ppDom VV EU (ntA0 C) WW :=
    ⟨(hyV'.trans_le (min_le_right _ _) : ‖y.1‖ < ntA0 C), hyr.trans_le (ntIdxRad_le C hcap)⟩
  have hfib := (p1b3Rho_eq_self_iff C y.1 _).1 hρ
  refine (ntProj_eq_self_iff C isCutoff_stdCutoff hpa y.2).2 fun j hj l => ?_
  have hR := p1b4_len C hpa hj
  have ha0 : ‖y.1 j‖ < (ntFiMod C j).r :=
    ((norm_le_pi_norm y.1 j).trans_lt hp.1).trans_le (ntA0_le C j)
  have hQ := p1b4_anti_of_idxTh C j hj ha0 _ (hfib j)
  have hD : ∀ k, ntSmGlDbarAnti C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength (y.1 j))
      (glTwist (y.1 j)) (ntNodeX C.A j) (ntNodeY C.A j) 0 (jStd.J (pt 2 : S2)) k
      (ntFiDn C j 0 y.2).1 = 0 := fun k => by
    have h1 := p1b4_fillG_anti_univ C hcap hb e j hp hj hR k
    rw [hQ k, zero_add] at h1
    have h2 := p1b4_K_anti C hDe j y.2 hR k
    have h3 := ntg1_van_sub h2 h1
    rw [← map_sub, sub_sub_cancel] at h3
    exact Neck.eq_zero_of_van_univ h3
  exact p1b4_phi_eq_zero C hj (ntSpA1_half C (ntSp_coord C hpa j)) j y.2 hD l

end Fib

/-! ## 5. The named inputs without `fixed` -/

section Inputs

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {X : ScBanach} {S : ScSplicing (ScBanach.const V) X univ} {ρ ρ' : ℝ} (hρ : ρ ≤ ρ')
  {O : Set ((parDom V X) 0)} (hO : ∀ x, x ∈ O ↔ x ∈ S.core ∧ ‖x.2‖ < ρ)
  {Φ : P1FibFam V} (hSr : ∀ a, a ∈ S.V → ‖a‖ < Φ.r)

set_option hygiene false in
local notation "DD" => p1b3Base hρ hO hSr

/-- **The named inputs of `P1B3Inputs` other than `fixed`**: the filler on `ker π_{e₁}` is an
isomorphism at the smooth points of `O` with `e₁ ≠ 0`, and Propositions 4.7, 4.23, 4.25 hold for
`v ↦ g(v + e)` at the smooth points of `O`. -/
structure P1B4Inputs (g : (parDom V X) 0 → Φ.X 0) : Prop where
  filler : ∀ e ∈ O, e ∈ (parDom V X).smooth → e.1 ≠ 0 → P1B3Filler S Φ (DD).r.U g e
  coord : ∀ e ∈ O, e ∈ (parDom V X).smooth → P1B3Coord Φ (DD).r.U g e

variable {hρ hO hSr} in
/-- `P1B4Inputs` and the field `fixed` give `P1B3Inputs`. -/
theorem P1B4Inputs.toP1B3 {g : (parDom V X) 0 → Φ.X 0} (h : P1B4Inputs hρ hO hSr g)
    (hfix : ∀ y ∈ (DD).r.U, Φ.P y.1 0 (g y) = g y → S.proj y.1 y.2 = y.2) :
    P1B3Inputs hρ hO hSr g :=
  ⟨hfix, h.filler, h.coord⟩

end Inputs

section InputsTaut

variable {X : ScBanach} {S : ScSplicing (ScBanach.const ℂ) X univ} {ρ ρ' : ℝ} (hρ : ρ ≤ ρ')
  {O : Set ((parDom ℂ X) 0)} (hO : ∀ x, x ∈ O ↔ x ∈ S.core ∧ ‖x.2‖ < ρ)
  {ρ₁ : ℝ} (hSV : ∀ a, a ∈ S.V ↔ ‖a‖ < ρ₁) (hρ₁ : 0 < ρ₁) (hS0 : ∀ η, S.proj 0 η = η)

/-- **`P1B4Inputs` can be met**: the tautological section `g(a, η) = η` and the family `π_a`. -/
theorem p1b4_taut_inputs : P1B4Inputs (Φ := p1btFam S hSV hρ₁ hS0) hρ hO
    (fun a ha => (hSV a).1 ha) (fun x : (parDom ℂ X) 0 => x.2) :=
  have h := p1b3_taut_inputs hρ hO hSV hρ₁ hS0
  ⟨h.filler, h.coord⟩

end InputsTaut

/-! ## 6. The Cauchy–Riemann section over a tree chart, with `P1B3InFib` and `fixed` discharged -/

section Main

variable (hcap : NTNodeDiscs c)
  {e : Fin T.k → (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0} {r : ℝ}
  (hrR : r ≤ ntIdxRad C hcap)
  (hr : 0 < r) {n : ℤ} {dk dK : ℕ}

/-- **The named inputs for `f′` from `P1B4Inputs`**, under `NTCapBall` and `NTDeNear C e 1`. -/
theorem p1b4_inputs (hb : NTCapBall C (ntPtdRad C hcap)) (hDe : NTDeNear C e 1)
    (hin : P1B4Inputs (S := p1b3Spl C) (Φ := p1b3Fam C) hrR (fun _ => Iff.rfl) (p1b3_hSr C)
      (ntFillG C hcap e)) :
    P1B3Inputs (S := p1b3Spl C) (Φ := p1b3Fam C) hrR (fun _ => Iff.rfl) (p1b3_hSr C)
      (ntFillG C hcap e) :=
  hin.toP1B3 (p1b4_fixed C hcap hb hDe hrR)

/-- **The Cauchy–Riemann section over a tree chart is sc-Fredholm with tame germs**, under
`NTCapBall` and `NTDeNear C e 1`, from `P1B4Inputs` (the filler at `aⱼ ≠ 0` and the coordinate
statements at the smooth points). -/
theorem p1b4_tree_isScFredholmSectionTame (hb : NTCapBall C (ntPtdRad C hcap))
    (hDe : NTDeNear C e 1) (hmain : NTFinMainOf C hcap (ntFillG C hcap e) n dk dK)
    (hin : P1B4Inputs (S := p1b3Spl C) (Φ := p1b3Fam C) hrR (fun _ => Iff.rfl) (p1b3_hSr C)
      (ntFillG C hcap e)) :
    (p1bgBundle (p1b3_isScRetract C r) (p1b3O0 C hr) (p1b3DB C hcap hrR)).IsScFredholmSection
        (p1bgSec (p1b3_hgK C (p1b4_inFib C hcap hb hDe hrR))) ∧
      (p1bgBundle (p1b3_isScRetract C r) (p1b3O0 C hr)
        (p1b3DB C hcap hrR)).IsScFredholmSectionTame
          (p1bgSec (p1b3_hgK C (p1b4_inFib C hcap hb hDe hrR))) :=
  p1b3_tree_isScFredholmSectionTame C hrR hr hmain (p1b4_inFib C hcap hb hDe hrR)
    (p1b4_inputs C hcap hrR hb hDe hin)

end Main

/-- **The ghost-bubble chart `N_s` (`sphTree2`, one node)**: on the chart of
`nt_mainG_sphTree2`, for every smooth point `e` with `NTDeNear C e 1` (e.g. `e = 0`) and every
`0 < r ≤ ntIdxRad`, `f′` lies in the fibre over the core (`P1B3InFib`), and from `P1B4Inputs`
the Cauchy–Riemann section of the bundle with fibres `ρ_a(F_c)` is sc-Fredholm with tame
germs. -/
theorem p1b4_sphTree2 :
    ∃ C : NTChart sphTree2 ntCentre2, NeckSmooth C.A ∧ C.L = p1NLoc ∧
      NTCapBall C (ntPtdRad C ntNodeDiscs_centre2) ∧
      ∀ {e : Fin sphTree2.k → (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0},
        (∀ j, e j ∈ (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)).smooth) →
        NTDeNear C e 1 →
        ∀ {r : ℝ} (hr : 0 < r) (hrR : r ≤ ntIdxRad C ntNodeDiscs_centre2),
          P1B3InFib C ntNodeDiscs_centre2 e r ∧
          ∀ hF : P1B3InFib C ntNodeDiscs_centre2 e r,
          P1B4Inputs (S := p1b3Spl C) (Φ := p1b3Fam C) hrR (fun _ => Iff.rfl) (p1b3_hSr C)
            (ntFillG C ntNodeDiscs_centre2 e) →
          (p1bgBundle (p1b3_isScRetract C r) (p1b3O0 C hr)
              (p1b3DB C ntNodeDiscs_centre2 hrR)).IsScFredholmSection (p1bgSec (p1b3_hgK C hF)) ∧
            (p1bgBundle (p1b3_isScRetract C r) (p1b3O0 C hr)
              (p1b3DB C ntNodeDiscs_centre2 hrR)).IsScFredholmSectionTame
                (p1bgSec (p1b3_hgK C hF)) := by
  obtain ⟨C, hN, hL, -, -, -, hmain⟩ := nt_mainG_sphTree2
  have hb := ntCapBall_p1NLoc C hL (ntPtdRad C ntNodeDiscs_centre2)
  exact ⟨C, hN, hL, hb, fun he hDe _ hr hrR =>
    ⟨p1b4_inFib C _ hb hDe hrR, fun _ hin =>
      p1b4_tree_isScFredholmSectionTame C _ hrR hr hb hDe (hmain he) hin⟩⟩

/-- **The chart of `chain3` (two nodes)**: the same statement. -/
theorem p1b4_chain3 :
    ∃ C : NTChart chain3 ntCentre3, NeckSmooth C.A ∧ C.L = p1NLoc ∧
      NTCapBall C (ntPtdRad C ntNodeDiscs_centre3) ∧
      ∀ {e : Fin chain3.k → (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0},
        (∀ j, e j ∈ (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)).smooth) →
        NTDeNear C e 1 →
        ∀ {r : ℝ} (hr : 0 < r) (hrR : r ≤ ntIdxRad C ntNodeDiscs_centre3),
          P1B3InFib C ntNodeDiscs_centre3 e r ∧
          ∀ hF : P1B3InFib C ntNodeDiscs_centre3 e r,
          P1B4Inputs (S := p1b3Spl C) (Φ := p1b3Fam C) hrR (fun _ => Iff.rfl) (p1b3_hSr C)
            (ntFillG C ntNodeDiscs_centre3 e) →
          (p1bgBundle (p1b3_isScRetract C r) (p1b3O0 C hr)
              (p1b3DB C ntNodeDiscs_centre3 hrR)).IsScFredholmSection (p1bgSec (p1b3_hgK C hF)) ∧
            (p1bgBundle (p1b3_isScRetract C r) (p1b3O0 C hr)
              (p1b3DB C ntNodeDiscs_centre3 hrR)).IsScFredholmSectionTame
                (p1bgSec (p1b3_hgK C hF)) := by
  obtain ⟨C, hN, hL, -, -, -, hmain⟩ := nt_mainG_chain3
  have hb := ntCapBall_p1NLoc C hL (ntPtdRad C ntNodeDiscs_centre3)
  exact ⟨C, hN, hL, hb, fun he hDe _ hr hrR =>
    ⟨p1b4_inFib C _ hb hDe hrR, fun _ hin =>
      p1b4_tree_isScFredholmSectionTame C _ hrR hr hb hDe (hmain he) hin⟩⟩

/-- **`NTDeNear C e 1` holds for `e = 0`**, a smooth point. -/
theorem p1b4_deNear_zero : NTDeNear C (fun _ => 0) 1 ∧
    ∀ j : Fin T.k, (fun _ => (0 : SC 0)) j ∈ (SC).smooth :=
  ⟨ntDeNear_zero C 1, fun _ => Submodule.zero_mem _⟩

end GWMemoir
