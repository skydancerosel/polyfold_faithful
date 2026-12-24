import SFT.Orbit.OrbitProfile
import SFT.Orbit.PolyfoldTools
import SFT.Orbit.Submersion

/-!
# The domain `V` of the gluing at a periodic orbit and the gluing parameter `a : V → 𝔹_D`

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), Definitions 3.12, 3.17, Lemmas 3.13, 3.18; blueprint 6.1,
6.3, 6.4.

* `zdLift_fst`, `zdLift_snd`, `zdLift_angle`: the element of `Z_D` with the parameters `(c^x, c^y, m, ϑ, h)`:
  `ũ^x(σ⁺(s,t)) = (Ts + c^x, γ₀(kt + m)) + h^x(s,t)`, `ũ^y(σ⁻(s',t')) = (Ts' + c^y, γ₀(kt' + m + kϑ)) + h^y(s',t')`.
* `zdC u = c^y - c^x`, `zdC_zdLift`, `isScSmoothMap_zdC`.
* **`vSet D o ⊆ [0,1) × Z_D`**: the pairs `(r, u)` with `r = 0`, or `φ(r) + c^y - c^x > T φ(1/4)`; this is the condition
  `φ⁻¹((φ(r) + c^y - c^x)/T) ∈ (0, 1/4)` of the source (`mem_vSet_iff_exists`).
* **`isOpen_vSet`**, `zero_mem_vSet`: `V` is open and contains `{0} × Z_D`; **`vPolyfold D o`**: the M-polyfold `V`;
  **`isSubmersive_rBar`** (Lemma 3.13): `r̄ : V → [0,1)` is sc-smooth, surjective and submersive.
* **`aBar : [0,1) × Z_D → 𝔹_D`** (used on `V`): `a(r, u) = ρ(r, c^y - c^x) · [x̂, ŷ]`; `mul_expProfile_aBar`:
  `T φ(|a|) = φ(r) + c^y - c^x`; `coord_aBar_zdLift`; **`isScSmoothOn_coord_aBar`** (Lemma 3.18).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology
open scoped ContDiff Manifold
open Polyfold Polyfold.MPolyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck

noncomputable section

namespace SFT

open PointedDisk DiskPair

variable {N : ℕ} {D : DiskPair} {o : WOrbitRN N}

/-! ## 1. The parameters of an element of `Z_D` -/

section Params

instance zd_metrizable : TopologicalSpace.MetrizableSpace (ZD D o) := (zdPolyfold D o).metrizableSpace

instance icoZD_paracompact : ParacompactSpace (Ico (0 : ℝ) 1 × ZD D o) :=
  paracompactSpace_of_metrizableSpace _

/-- The identity `const V ⊕ const W → const (V × W)`. -/
def constProdOp (V W : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [FiniteDimensional ℝ W] :
    ScOperator ((ScBanach.const V).prod (ScBanach.const W)) (ScBanach.const (V × W)) where
  lvl _ := ContinuousLinearMap.id ℝ (V × W)
  incl_comm _ _ := rfl

variable {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls) (x₀ : D.X.Dec) (y₀ : D.Y.Dec)

lemma zdLift_fst (p : (zdSc o) 0) (q : HalfP) : (zdLift hγ₀ x₀ y₀ p).1.1 (sigmaP x₀ q) =
    (o.T * q.1 + p.1.1, γ₀ (o.k • q.2 + (p.1.2.2.1 : S1))) + valP p.2 q := by
  change (stdLift hγ₀ x₀ y₀ p.1).1.1 (sigmaP x₀ q) + (diskFun x₀ y₀ p.2).1 (sigmaP x₀ q) = _
  rw [diskFun_fst, stdLift, xi_fst]

lemma zdLift_snd (p : (zdSc o) 0) (q : HalfN) : (zdLift hγ₀ x₀ y₀ p).1.2.2 (sigmaN y₀ q) =
    (o.T * q.1 + p.1.2.1, γ₀ (o.k • q.2 + (p.1.2.2.1 : S1) + o.k • (p.1.2.2.2 : S1))) + valN p.2 q := by
  change (stdLift hγ₀ x₀ y₀ p.1).1.2.2 (sigmaN y₀ q) + (diskFun x₀ y₀ p.2).2 (sigmaN y₀ q) = _
  rw [diskFun_snd, stdLift, xi_snd]

lemma zdLift_angle (p : (zdSc o) 0) :
    (zdLift hγ₀ x₀ y₀ p).1.2.1 = ang x₀ ((-(p.1.2.2.2 : S1)) +ᵥ y₀) := rfl

lemma zdLift_surjective : Surjective (zdLift hγ₀ x₀ y₀) := fun u => by
  obtain ⟨U, k, hu, -, h⟩ := exists_zdLift_section hγ₀ x₀ y₀ u
  exact ⟨k u, h u hu⟩

/-- The difference `c^y - c^x` of the asymptotic constants of an element of `Z_D`. -/
def zdC (u : ZD D o) : ℝ :=
  (Function.surjInv (zdLift_surjective (D := D) o.nonempty_cls.some_mem (Classical.arbitrary _)
    (Classical.arbitrary _)) u).1.2.1 -
  (Function.surjInv (zdLift_surjective (D := D) o.nonempty_cls.some_mem (Classical.arbitrary _)
    (Classical.arbitrary _)) u).1.1

/-- The standard map of an element of `Z_D` does not depend on the coordinates. -/
lemma stdLift_eq_of_zdLift_eq {γ₁ : S1 → RN N} (hγ₁ : γ₁ ∈ o.cls) {x₁ : D.X.Dec} {y₁ : D.Y.Dec}
    {p p' : (zdSc o) 0} (h : zdLift hγ₀ x₀ y₀ p = zdLift hγ₁ x₁ y₁ p') :
    stdLift hγ₀ x₀ y₀ p.1 = stdLift hγ₁ x₁ y₁ p'.1 :=
  (psiT_inj (hd := o.δ_pos.le) (hk := by norm_num) o.δ_pos (diskFun_mem (m := 0) x₀ y₀ p.2)
    (diskFun_mem (m := 0) x₁ y₁ p'.2) (congrArg Subtype.val h)).1

/-- The constants `c^x`, `c^y` do not depend on the coordinates. -/
lemma const_eq_of_zdLift_eq {γ₁ : S1 → RN N} (hγ₁ : γ₁ ∈ o.cls) {x₁ : D.X.Dec} {y₁ : D.Y.Dec}
    {p p' : (zdSc o) 0} (h : zdLift hγ₀ x₀ y₀ p = zdLift hγ₁ x₁ y₁ p') :
    p.1.1 = p'.1.1 ∧ p.1.2.1 = p'.1.2.1 := by
  have h1 := stdLift_eq_of_zdLift_eq hγ₀ x₀ y₀ hγ₁ h
  obtain ⟨μ, rfl⟩ := o.exists_shift hγ₀ hγ₁
  have h2 := h1.trans (xi_change hγ₀ μ x₀ x₁ y₀ y₁ p'.1.1 p'.1.2.1 _ _)
  have h3 := (xi hγ₀ x₀ y₀).injective h2
  change (p.1.1, p.1.2.1, _, _) = (_, _, _, _) at h3
  exact ⟨(Prod.ext_iff.1 h3).1, (Prod.ext_iff.1 (Prod.ext_iff.1 h3).2).1⟩

theorem zdC_zdLift (p : (zdSc o) 0) : zdC (zdLift hγ₀ x₀ y₀ p) = p.1.2.1 - p.1.1 := by
  have h := const_eq_of_zdLift_eq _ _ _ hγ₀ (surjInv_eq (zdLift_surjective (D := D)
    o.nonempty_cls.some_mem (Classical.arbitrary _) (Classical.arbitrary _)) (zdLift hγ₀ x₀ y₀ p))
  rw [zdC, h.1, h.2]

/-- The space `(ℝ × ℝ⁴) ⊕ H^{3,δ}` of the parameters `(r, (c^x, c^y, m, ϑ), h)`. -/
abbrev rParSc (o : WOrbitRN N) : ScBanach := (ScBanach.const (ℝ × W4)).prod (WeightedOrbit.sc o)

/-- **Maps from `[0,1) × Z_D`**: a map on an open set is sc-smooth if near every point it is an sc-smooth function
`g(r, (c^x, c^y, m, ϑ), h)` of the parameters, `g` defined on an open subset of `ℝ × ℝ⁴ × H^{3,δ}`. -/
theorem isScSmoothOn_of_lift {Z : Type*} [TopologicalSpace Z] [T2Space Z] [ParacompactSpace Z]
    {S : MPolyfold Z} {f : Ico (0 : ℝ) 1 × ZD D o → Z} {U : Set (Ico (0 : ℝ) 1 × ZD D o)} (hU : IsOpen U)
    (h : ∀ (r : Ico (0 : ℝ) 1) (p : (zdSc o) 0), (r, zdLift hγ₀ x₀ y₀ p) ∈ U →
      ∃ (O : Set ((rParSc o) 0)) (g : (rParSc o) 0 → Z), (((r : ℝ), p.1), p.2) ∈ O ∧
        (scPolyfold (rParSc o)).IsScSmoothOn S g O ∧
        ∀ (r' : Ico (0 : ℝ) 1) (p' : (zdSc o) 0), (r', zdLift hγ₀ x₀ y₀ p') ∈ U →
          (((r' : ℝ), p'.1), p'.2) ∈ O → g (((r' : ℝ), p'.1), p'.2) = f (r', zdLift hγ₀ x₀ y₀ p')) :
    (icoPolyfold.prod (zdPolyfold D o)).IsScSmoothOn S f U := by
  refine IsScSmoothOn.of_locally hU fun ⟨r, u⟩ hru => ?_
  obtain ⟨W, κ, huW, hκ, hl⟩ := exists_zdLift_section hγ₀ x₀ y₀ u
  obtain ⟨O, g, hO, hg, hgf⟩ := h r (κ u) (by rw [hl u huW]; exact hru)
  set l : Ico (0 : ℝ) 1 × ZD D o → (rParSc o) 0 := fun q => (((q.1 : ℝ), (κ q.2).1), (κ q.2).2)
  have hW2 : IsOpen {q : Ico (0 : ℝ) 1 × ZD D o | q.2 ∈ W} := hκ.isOpen.preimage continuous_snd
  have h1 : (icoPolyfold.prod (zdPolyfold D o)).IsScSmoothOn (scPolyfold (zdSc o)) (fun q => κ q.2)
      {q | q.2 ∈ W} := IsScSmoothOn.comp hκ ((isScSmoothMap_snd _ _).mono hW2 (subset_univ _)) fun q hq => hq
  have h2 : (icoPolyfold.prod (zdPolyfold D o)).IsScSmoothMap (scPolyfold (ScBanach.const ℝ))
      (fun q => (q.1 : ℝ)) := IsScSmoothOn.comp isScSmoothMap_ico_val (isScSmoothMap_fst _ _) (mapsTo_univ _ _)
  have h3 : (icoPolyfold.prod (zdPolyfold D o)).IsScSmoothOn (scPolyfold (ScBanach.const W4))
      (fun q => (κ q.2).1) {q | q.2 ∈ W} := IsScSmoothOn.comp isScSmoothMap_sc_fst h1 (mapsTo_univ _ _)
  have h4 : (icoPolyfold.prod (zdPolyfold D o)).IsScSmoothOn (scPolyfold (WeightedOrbit.sc o))
      (fun q => (κ q.2).2) {q | q.2 ∈ W} := IsScSmoothOn.comp isScSmoothMap_sc_snd h1 (mapsTo_univ _ _)
  have h5 := isScSmoothOn_sc_pair (h2.mono hW2 (subset_univ _)) h3
  have h6 : (icoPolyfold.prod (zdPolyfold D o)).IsScSmoothOn (scPolyfold (ScBanach.const (ℝ × W4)))
      (fun q => ((q.1 : ℝ), (κ q.2).1)) {q | q.2 ∈ W} :=
    IsScSmoothOn.comp (isScSmoothMap_op (constProdOp ℝ W4)) h5 (mapsTo_univ _ _)
  have h7 : (icoPolyfold.prod (zdPolyfold D o)).IsScSmoothOn (scPolyfold (rParSc o)) l {q | q.2 ∈ W} :=
    isScSmoothOn_sc_pair h6 h4
  have hlO : IsOpen ({q | q.2 ∈ W} ∩ l ⁻¹' O) := h7.continuousOn.isOpen_inter_preimage hW2 hg.isOpen
  refine ⟨({q | q.2 ∈ W} ∩ l ⁻¹' O) ∩ U, hlO.inter hU, ⟨⟨huW, hO⟩, hru⟩, inter_subset_right, ?_⟩
  refine (IsScSmoothOn.comp hg (h7.mono (hlO.inter hU) fun q hq => hq.1.1) fun q hq => hq.1.2).congr
    fun q hq => ?_
  have h8 := hgf q.1 (κ q.2) (by rw [hl q.2 hq.1.1]; exact hq.2) hq.1.2
  rw [hl q.2 hq.1.1] at h8
  exact h8

theorem isScSmoothMap_zdC : (zdPolyfold D o).IsScSmoothMap (scPolyfold (ScBanach.const ℝ)) zdC := by
  refine IsScSmoothOn.of_locally isOpen_univ fun u _ => ?_
  obtain ⟨W, κ, huW, hκ, hl⟩ := exists_zdLift_section (o := o) o.nonempty_cls.some_mem
    (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) u
  have h1 : (scPolyfold (ScBanach.const W4)).IsScSmoothMap (scPolyfold (ScBanach.const ℝ))
      (fun w : W4 => w.2.1 - w.1) := isScSmoothOn_sc isOpen_univ
    (IsScSmooth.of_contDiffOn_finiteDimensional (isScDomain_univ _)
      ((contDiff_fst.comp contDiff_snd).sub contDiff_fst).contDiffOn)
  refine ⟨W, hκ.isOpen, huW, subset_univ _, (IsScSmoothOn.comp h1
    (IsScSmoothOn.comp isScSmoothMap_sc_fst hκ (mapsTo_univ _ _)) (mapsTo_univ _ _)).congr fun v hv => ?_⟩
  have h2 := zdC_zdLift (o := o) o.nonempty_cls.some_mem
    (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) (κ v)
  rw [hl v hv] at h2
  exact h2.symm

end Params

/-! ## 2. The set `V` -/

section V

variable (D o) in
/-- **The set `V ⊆ [0,1) × Z_D`** (Definition 3.12): `r = 0`, or `φ(r) + c^y - c^x > T (e⁴ - e)`. -/
def vSet : Set (Ico (0 : ℝ) 1 × ZD D o) := {p | ((p.1 : ℝ), zdC p.2) ∈ lengthDomain o.T}

/-- `V` contains `{0} × Z_D`. -/
lemma zero_mem_vSet {r : Ico (0 : ℝ) 1} (hr : (r : ℝ) = 0) (u : ZD D o) : (r, u) ∈ vSet D o := by
  change ((r : ℝ), zdC u) ∈ lengthDomain o.T
  rw [hr]; exact zero_mem_lengthDomain _ _

/-- **The condition of the source**: for `r > 0`, `(r, u) ∈ V` if and only if `φ⁻¹((φ(r) + c^y - c^x)/T) ∈ (0, 1/4)`. -/
theorem mem_vSet_iff_exists {r : Ico (0 : ℝ) 1} (hr : 0 < (r : ℝ)) (u : ZD D o) :
    (r, u) ∈ vSet D o ↔ ∃ ρ ∈ Ioo (0 : ℝ) (1 / 4), o.T * expProfile ρ = expProfile r + zdC u :=
  mem_lengthDomain_iff_exists o.T_pos hr r.2.2

/-- **`V` is open in `[0,1) × Z_D`** (Lemma 3.13). -/
theorem isOpen_vSet : IsOpen (vSet D o) := by
  have h : vSet D o = (fun p : Ico (0 : ℝ) 1 × ZD D o => ((p.1 : ℝ), zdC p.2)) ⁻¹' lengthOpen o.T := by
    ext p
    change _ ∈ lengthDomain o.T ↔ _
    rw [lengthDomain_eq o.T_pos]
    exact and_iff_left ⟨p.1.2.1, p.1.2.2⟩
  rw [h]
  exact (isOpen_lengthOpen o.T).preimage ((continuous_subtype_val.comp continuous_fst).prodMk
    ((continuousOn_univ.1 isScSmoothMap_zdC.continuousOn).comp continuous_snd))

instance vSet_paracompact : ParacompactSpace (vSet D o) := paracompactSpace_of_metrizableSpace _

instance vSet_ico_paracompact : ParacompactSpace (vSet D o × Ico (0 : ℝ) 1) :=
  paracompactSpace_of_metrizableSpace _

variable (D o) in
/-- **`V` as an M-polyfold**, an open subset of `[0,1) × Z_D`. -/
def vPolyfold : MPolyfold (vSet D o) :=
  subPolyfold (isSubMPolyfold_of_isOpen (icoPolyfold.prod (zdPolyfold D o)) (isOpen_vSet (D := D) (o := o)))

lemma isScSmoothMap_v_val : (vPolyfold D o).IsScSmoothMap (icoPolyfold.prod (zdPolyfold D o)) Subtype.val :=
  subPolyfold_inclusion_isScSmooth _

instance zd_nonempty : Nonempty (ZD D o) := ⟨zdLift o.nonempty_cls.some_mem (Classical.arbitrary _) (Classical.arbitrary _) 0⟩

/-- For every `r ∈ [0,1)` there is an element of `V`. -/
lemma exists_mem_vSet (r : Ico (0 : ℝ) 1) : ∃ u : ZD D o, (r, u) ∈ vSet D o := by
  set M := o.T * (Real.exp 4 - Real.exp 1) - expProfile r + 1 with hM
  refine ⟨zdLift o.nonempty_cls.some_mem (Classical.arbitrary _) (Classical.arbitrary _)
    ((0, M, 0, 0), 0), ?_⟩
  change ((r : ℝ), zdC _) ∈ lengthDomain o.T
  rw [zdC_zdLift]
  refine ⟨r.2.1, r.2.2, Or.inr ?_⟩
  change _ < expProfile r + (M - 0)
  rw [hM]; linarith

/-- **Lemma 3.13**: `r̄ : V → [0,1)` is sc-smooth, surjective and submersive. -/
theorem isSubmersive_rBar : IsSubmersive (vPolyfold D o) icoPolyfold (fun p : vSet D o => p.1.1) := by
  have h1 : ParacompactSpace ((Ico (0 : ℝ) 1 × ZD D o) × Ico (0 : ℝ) 1) :=
    paracompactSpace_of_metrizableSpace _
  exact (isSubmersive_fst icoPolyfold (zdPolyfold D o)).restrict_isOpen isOpen_vSet fun r => by
    obtain ⟨u, hu⟩ := exists_mem_vSet (D := D) (o := o) r
    exact ⟨(r, u), hu, rfl⟩

end V

/-! ## 3. The gluing parameter -/

section A

lemma rho_mem_Ico {p : Ico (0 : ℝ) 1 × ZD D o} (h : p ∈ vSet D o) :
    orbitRho o.T p.1 (zdC p.2) ∈ Ico (0 : ℝ) (1 / 4) :=
  ⟨orbitRho_nonneg p.1.2.1 (lengthDomain_subset_rhoDomain o.T_pos h), orbitRho_lt_quarter o.T_pos h⟩

open Classical in
/-- **The gluing parameter `a(r, u) = ρ(r, c^y - c^x) · [x̂, ŷ]`** (Definition 3.17), for `(r, u) ∈ V`; outside of `V`
the value is `0`. -/
def aBar (p : Ico (0 : ℝ) 1 × ZD D o) : D.GluePar :=
  if h : p ∈ vSet D o then GluePar.mk ⟨_, rho_mem_Ico h⟩ p.2.1.2.1
  else GluePar.mk ⟨0, by norm_num⟩ p.2.1.2.1

lemma aBar_of_mem {p : Ico (0 : ℝ) 1 × ZD D o} (h : p ∈ vSet D o) :
    aBar p = GluePar.mk ⟨_, rho_mem_Ico h⟩ p.2.1.2.1 := dif_pos h

lemma abs_aBar {p : Ico (0 : ℝ) 1 × ZD D o} (h : p ∈ vSet D o) :
    (aBar p).abs = orbitRho o.T p.1 (zdC p.2) := by rw [aBar_of_mem h]; rfl

/-- `a = 0` if and only if `r = 0`. -/
lemma abs_aBar_eq_zero_iff {p : Ico (0 : ℝ) 1 × ZD D o} (h : p ∈ vSet D o) :
    (aBar p).abs = 0 ↔ (p.1 : ℝ) = 0 := by
  rw [abs_aBar h]; exact orbitRho_eq_zero_iff (lengthDomain_subset_rhoDomain o.T_pos h)

/-- **`T φ(|a|) = φ(r) + c^y - c^x`** for `r > 0`. -/
theorem mul_expProfile_aBar {p : Ico (0 : ℝ) 1 × ZD D o} (h : p ∈ vSet D o) (hr : 0 < (p.1 : ℝ)) :
    o.T * expProfile (aBar p).abs = expProfile p.1 + zdC p.2 := by
  rw [abs_aBar h]; exact orbitRho_spec o.T_pos hr (lengthDomain_subset_rhoDomain o.T_pos h)

variable {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls) (x₀ : D.X.Dec) (y₀ : D.Y.Dec)

/-- **The coordinate of `a`** is the function `ρ(r, c^y - c^x) e^{-2πiϑ}` of the parameters. -/
theorem coord_aBar_zdLift {r : Ico (0 : ℝ) 1} {p : (zdSc o) 0} (h : (r, zdLift hγ₀ x₀ y₀ p) ∈ vSet D o) :
    GluePar.coord x₀ y₀ (aBar (r, zdLift hγ₀ x₀ y₀ p)) =
      orbitGluing o.T r (p.1.2.1 - p.1.1) p.1.2.2.2 := by
  have h1 : (aBar (r, zdLift hγ₀ x₀ y₀ p)) = GluePar.mk ⟨_, rho_mem_Ico h⟩
      (ang x₀ ((-(p.1.2.2.2 : S1)) +ᵥ y₀)) := aBar_of_mem h
  rw [h1, GluePar.coord_mk, angleEquiv_ang, vsub_self, vadd_vsub, zero_add, orbitGluing]
  change ((orbitRho o.T r (zdC (zdLift hγ₀ x₀ y₀ p)) : ℝ) : ℂ) * _ = _
  rw [zdC_zdLift, ← AddCircle.coe_neg, cis_coe]
  congr 2; push_cast; ring

/-- The open set of the `(r, c^x, c^y, m, ϑ)` with `(r, c^y - c^x)` in the domain of `ρ`, `ρ < 1/4`. -/
def parOpen (T : ℝ) : Set (ℝ × W4) := {q | (q.1, q.2.2.1 - q.2.1) ∈ lengthOpen T}

lemma contDiff_parC : ContDiff ℝ ∞ fun q : ℝ × W4 => (q.1, q.2.2.1 - q.2.1) := by fun_prop

lemma isOpen_parOpen (T : ℝ) : IsOpen (parOpen T) :=
  (isOpen_lengthOpen T).preimage contDiff_parC.continuous

lemma mem_parOpen {r : Ico (0 : ℝ) 1} {p : (zdSc o) 0} (h : (r, zdLift hγ₀ x₀ y₀ p) ∈ vSet D o) :
    (((r : ℝ), p.1) : ℝ × W4) ∈ parOpen o.T := by
  have h1 : ((r : ℝ), zdC (zdLift hγ₀ x₀ y₀ p)) ∈ lengthDomain o.T := h
  rw [zdC_zdLift, lengthDomain_eq o.T_pos] at h1
  exact h1.1

/-- The coordinate of `a` as a function of the parameters. -/
def parGl (T : ℝ) (q : ℝ × W4) : ℂ := orbitGluing T q.1 (q.2.2.1 - q.2.1) q.2.2.2.2

lemma contDiffOn_parGl (T : ℝ) : ContDiffOn ℝ ∞ (parGl T) (parOpen T) := by
  have h : ContDiff ℝ ∞ fun q : ℝ × W4 => ((q.1, q.2.2.1 - q.2.1), q.2.2.2.2) := by fun_prop
  exact (contDiffOn_orbitGluing T).comp h.contDiffOn fun _ hq => ⟨hq.1, mem_univ _⟩

/-- A smooth map on an open subset of a finite-dimensional space is sc-smooth. -/
lemma isScSmoothOn_const_const {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [CompleteSpace V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [CompleteSpace W] {f : V → W} {O : Set V} (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ f O) :
    (scPolyfold (ScBanach.const V)).IsScSmoothOn (scPolyfold (ScBanach.const W)) f O :=
  isScSmoothOn_sc hO (IsScSmooth.of_contDiffOn_finiteDimensional
    (⟨isPartialQuadrant_univ _, O, hO, (inter_univ _).symm⟩ :
      IsRelOpenInQuadrant (ScBanach.const V) univ O).isScDomain hf)

/-- **Lemma 3.18**: `a : V → 𝔹_D` is sc-smooth: its coordinate is, for all decorations `x̂₀`, `ŷ₀`. -/
theorem isScSmoothOn_coord_aBar : (icoPolyfold.prod (zdPolyfold D o)).IsScSmoothOn
    (scPolyfold (ScBanach.const ℂ)) (fun p => GluePar.coord x₀ y₀ (aBar p)) (vSet D o) := by
  refine isScSmoothOn_of_lift o.nonempty_cls.some_mem x₀ y₀ isOpen_vSet fun r p hp =>
    ⟨{q | q.1 ∈ parOpen o.T}, fun q => parGl o.T q.1, mem_parOpen _ x₀ y₀ hp, ?_, fun r' p' h' _ =>
      (coord_aBar_zdLift _ x₀ y₀ h').symm⟩
  exact IsScSmoothOn.comp (isScSmoothOn_const_const (isOpen_parOpen o.T) (contDiffOn_parGl o.T))
    (isScSmoothMap_sc_fst.mono ((isOpen_parOpen o.T).preimage continuous_fst) (subset_univ _))
      fun q hq => hq

end A

end SFT
