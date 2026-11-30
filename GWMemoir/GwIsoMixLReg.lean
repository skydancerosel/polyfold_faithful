import GWMemoir.GwIsoMixD
import GWMemoir.GwIsoScOp

/-!
# The splicing isomorphism at the self-node on the levels `m ≥ 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the splicing
isomorphism `⊕_a`, pp. 45–47) and the scale `H^{3+m,δ_m}` of `H^{3,δ₀}_c` (p. 66), at the
self-node of `sphereNode` (`GWMemoir.GwIsoIsoCore`).

The splicing isomorphism `gwIsoIC_equiv` carries the core fibre `K_a` on level `0` onto the maps
`S_a → E` that are locally `H³`.  Here is its regularity form: **if `w ∈ K_a` and `⊕_a η_w` is
locally `H^{3+m}` at every point of the torus, then `w` lies on level `m`**, i.e. its blocks lie
in `H^{3+m,δ_m}`.  The proof follows the construction of the inverse of `⊕_a` in
`GWMemoir.GwIsoIsoSec` and `GWMemoir.GwIsoIsoRep` with the class `H^k` in place of `H³`:

* `gwIsoMixL_sobInvAt_W`, `gwIsoMixL_sobInvAt_hat`, **`gwIsoMixL_eta`**: for `f` locally `H^k`
  on `S_a`, the section `η = gwIsoIS_eta f` of `S²` spliced from `f` is locally `H^k` at every
  point of `S²` (it is constant near `±e₂`).
* `gwIsoMixL_disc`, `gwIsoMixL_neck`: the disc and neck representatives of a locally `H^k`
  section, constant near the nodal points, lie in `H^{k,δ}` for every `δ ≥ 0`.
* `gwIsoMixL_blocks`, `gwIsoMixL_isRep`: the level-`m` blocks of a locally `H^{3+m}` section,
  constant near `±e₂`, and their image on level `0` represents the section.
* **`gwIsoMixL_reg`**: the regularity statement for the splicing isomorphism.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The spliced section is locally `H^k` -/

section Lift

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {a : ℂ} {ha0 : a ≠ 0} {ha : ‖a‖ < 1 / 2} {k : ℕ}

/-- **The lift of a locally `H^k` map on `S_a` is locally `H^k` at every point of `ℂ`.** -/
theorem gwIsoMixL_sobInvAt_W {w : (gwIsoT_surf ha0 ha).S → E} (hw : ∀ x, SobInvHloc k w x)
    (ζ : ℂ) : SobInvAt sobInv_Lℂ k (gwIsoIS_W ha0 ha w) ζ := by
  set x : (gwIsoT_surf ha0 ha).S := (gwIsoT_e ha0 ha).symm (gwIsoT_pi (gwIsoT_P a) ζ)
  set v₀ := extChartAt 𝓘(ℝ, E2) x x
  have h1 : SobInvAt sobInv_LE2 k (fun v => gwIsoIS_W ha0 ha w (gwIsoT_E.symm v)) v₀ := by
    have := hw x
    unfold SobInvHloc at this
    refine this.congr (Eventually.of_forall fun v => ?_)
    simp only [comp_apply, gwIsoG_extChart_symm]
    rfl
  have hpi : gwIsoT_pi (gwIsoT_P a) (gwIsoT_E.symm v₀) = gwIsoT_pi (gwIsoT_P a) ζ := by
    have := (extChartAt 𝓘(ℝ, E2) x).left_inv (mem_extChartAt_source x)
    rw [gwIsoG_extChart_symm] at this
    exact (gwIsoT_e ha0 ha).symm.injective this
  set ζ₀ := gwIsoT_E.symm v₀
  have h2 : SobInvAt sobInv_Lℂ k (gwIsoIS_W ha0 ha w) ζ₀ := by
    have := h1.comp (L₁ := sobInv_Lℂ) (ψ := fun ζ => gwIsoT_E ζ)
      (φ := fun v => gwIsoT_E.symm v) (w := ζ₀) (by simp [ζ₀])
      (Eventually.of_forall fun ζ =>
        ⟨gwIsoT_E.toContinuousLinearEquiv.contDiff.contDiffAt, by simp,
          (gwIsoT_E.symm.toContinuousLinearEquiv : E2 →L[ℝ] ℂ).differentiableAt⟩)
    refine this.congr (Eventually.of_forall fun ζ => ?_)
    simp
  have h3 := h2.comp (L₁ := sobInv_Lℂ) (ψ := fun ξ => ξ + (ζ₀ - ζ))
    (φ := fun ξ => ξ - (ζ₀ - ζ)) (w := ζ) (by ring)
    (Eventually.of_forall fun ξ =>
      ⟨(contDiff_id.add contDiff_const).contDiffAt, by ring, differentiableAt_id.sub_const _⟩)
  refine h3.congr (Eventually.of_forall fun ξ => ?_)
  simp only [comp_apply]
  exact gwIsoIS_W_add w ξ _ (by rw [map_sub, hpi, sub_self])

end Lift

section Eta

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {a : ℂ} {ha0 : a ≠ 0} {ha : ‖a‖ < 1 / 2} {β : ℝ → ℝ} {k : ℕ}
  {w : (gwIsoT_surf ha0 ha).S → E}

/-- **`η̂` is locally `H^k` at every point of `ℂ`.** -/
theorem gwIsoMixL_sobInvAt_hat (hβ : IsCutoff β) (hw : ∀ x, SobInvHloc k w x) (ζ : ℂ) :
    SobInvAt sobInv_Lℂ k (gwIsoIS_hat ha0 ha β w) ζ := by
  have h1 : SobInvAt sobInv_Lℂ k (fun ζ => gwIsoIS_W ha0 ha w ζ - gwIsoIS_c ha0 ha w) ζ :=
    ((gwIsoMixL_sobInvAt_W hw ζ).add (sobInvAt_const sobInv_Lℂ (-gwIsoIS_c ha0 ha w) ζ)).congr
      (Eventually.of_forall fun _ => by simp [sub_eq_add_neg])
  have h2 := h1.smul (h := fun ζ => gwIsoIS_m β (glLength a) ζ.re)
    (Eventually.of_forall fun _ =>
      ((gwIsoIS_contDiff_m hβ _).comp Complex.reCLM.contDiff).contDiffAt)
  exact ((sobInvAt_const sobInv_Lℂ (gwIsoIS_c ha0 ha w) ζ).add h2).congr
    (Eventually.of_forall fun _ => rfl)

/-- A map equal to a constant near `y` is locally `H^k` at `y`. -/
lemma gwIsoMixL_sobInvHloc_const {F : S2 → E} {y : S2} {q : E} (h : ∀ᶠ z in 𝓝 y, F z = q) :
    SobInvHloc k F y := by
  unfold SobInvHloc
  refine (sobInvAt_const sobInv_LE2 q _).congr ?_
  have hc := continuousAt_extChartAt_symm (I := 𝓘(ℝ, E2)) y
  rw [ContinuousAt, extChartAt_to_inv] at hc
  filter_upwards [hc.eventually h] with v hv
  exact hv.symm

/-- **The section `η` spliced from a locally `H^k` map `w` on `S_a` is locally `H^k` at every
point of `S²`.** -/
theorem gwIsoMixL_eta (hβ : IsCutoff β) (hw : ∀ x, SobInvHloc k w x) (y : S2) :
    SobInvHloc k (gwIsoIS_eta ha0 ha β w) y := by
  by_cases h2 : y = pt 2
  · subst h2; exact gwIsoMixL_sobInvHloc_const (gwIsoIS_eta_nhds_pt2 hβ)
  by_cases hn : y = -pt 2
  · subst hn; exact gwIsoMixL_sobInvHloc_const (gwIsoIS_eta_nhds_neg hβ)
  rw [sobInvHloc_iff_hol (-1) (by norm_num) ((nodeSa_mem_chi_source_iff y).2 hn)]
  set u₀ := nodeU_chart y
  have hu0 : u₀ ≠ 0 := fun e => h2 ((nodeSa_chi_eq_zero_iff hn).1 e)
  set ζ₀ : ℂ := -(Complex.log u₀) / (2 * Real.pi)
  set p₀ : ℝ × ℝ := (ζ₀.re, ζ₀.im)
  have hLp : ∀ p : ℝ × ℝ, sobInv_Lℂ p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := fun p => by
    rw [sobInv_Lℂ, Complex.equivRealProdCLM_symm_apply]
  have hexp : expPolar p₀ = u₀ := by
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    rw [expPolar, show ((p₀.1 : ℂ) + (p₀.2 : ℂ) * Complex.I) = ζ₀ from Complex.re_add_im ζ₀]
    rw [show -2 * (Real.pi : ℂ) * ζ₀ = Complex.log u₀ by simp only [ζ₀]; field_simp,
      Complex.exp_log hu0]
  have hc : SobInvAt saGL k
      ((gwIsoIS_eta ha0 ha β w ∘ nodeU_chart.symm) ∘ expPolar) p₀ := by
    have := (gwIsoMixL_sobInvAt_hat hβ hw (sobInv_Lℂ p₀)).comp (L₁ := saGL)
      (ψ := fun p => sobInv_Lℂ p) (φ := fun ζ => sobInv_Lℂ.symm ζ) (w := p₀) rfl
      (Eventually.of_forall fun p => ⟨sobInv_Lℂ.contDiff.contDiffAt, by simp,
        (sobInv_Lℂ.symm : ℂ →L[ℝ] ℝ × ℝ).differentiableAt⟩)
    refine this.congr (Eventually.of_forall fun p => ?_)
    simp only [comp_apply, hLp]
    exact (gwIsoIS_eta_chi _).symm
  have := saG_sobInvAt_expPolar hc
  rw [hexp] at this
  exact this

end Eta

/-! ## 2. The blocks of a locally `H^k` section -/

section Blocks

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))} {η : S2 → E} {k : ℕ}

/-- **The disc representatives of a locally `H^k` section lie in `H^{k,δ}`.** -/
theorem gwIsoMixL_disc (hη : ∀ y, SobInvHloc k η y) (i : Fin A.nd)
    (l : Fin (Module.finrank ℝ E)) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ u : H k hδ, (H.val u : ℝ × ℝ → ℝ) =ᵐ[cyl] discRep A i l η := by
  set c : S2 := A.center i
  set ε := A.ε i
  set e := extChartAt 𝓘(ℝ, E2) c
  set z := e c
  have hε : ε ≠ 0 := (A.ε_pos i).ne'
  have hφ : ∀ x ∈ (chartAt E2 c).source,
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (chartAt E2 c) x := fun x hx =>
    (contMDiffOn_chart (I := 𝓘(ℝ, E2)) (x := c)).contMDiffAt
      ((chartAt E2 c).open_source.mem_nhds hx)
  have hφs : ∀ w ∈ (chartAt E2 c).target,
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (chartAt E2 c).symm w := fun w hw =>
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, E2)) (x := c)).contMDiffAt
      ((chartAt E2 c).open_target.mem_nhds hw)
  have hG : ∀ p, SobInvAt saGL k (fun p => η (e.symm (sobInv_pl sobInv_LE2 z ε p))) p := by
    intro p
    set v := sobInv_pl sobInv_LE2 z ε p
    have hv : v ∈ e.target := by rw [S2_target]; trivial
    have hy : e.symm v ∈ (chartAt E2 c).source := by
      rw [← extChartAt_source (I := 𝓘(ℝ, E2))]; exact e.map_target hv
    have h1 := (sobInvHloc_iff_chart sobInv_LE2 (chartAt E2 c) hφ hφs hy η).1 (hη _)
    rw [gwIsoU_chart_coe, gwIsoU_chart_symm_coe, e.right_inv hv] at h1
    exact h1.comp (ψ := sobInv_pl sobInv_LE2 z ε) (φ := sobInv_plInv sobInv_LE2 z ε) rfl
      (Eventually.of_forall fun q => ⟨(sobInv_contDiff_pl sobInv_LE2 z ε).contDiffAt,
        sobInv_plInv_pl sobInv_LE2 z hε q,
        (sobInv_contDiff_plInv sobInv_LE2 z ε).differentiable (by simp) _⟩)
  set F : ℝ × ℝ → ℝ := fun p => discCut p *
    crdL l (η (e.symm (sobInv_pl sobInv_LE2 z ε p))) with hFdef
  have hF : ∀ p, SobInvAt saGL k F p := fun p =>
    (gwIsoIR_sobInvAt_clm (hG p) (crdL l)).smul (h := discCut)
      (Eventually.of_forall fun _ => contDiff_discCut.contDiffAt)
  have hFe : discRep A i l η = F := by
    funext p
    simp only [discRep, gwIso_tcc, hFdef, crdL_apply, NodalSurface.discPt, sobInv_place_eq]
    rfl
  obtain ⟨u, hu⟩ := gwIsoIL_good (k := k) isCompact_closedDisc closedDisc_sub
    (fun x hx => by rw [hFdef]; simp only [discCut_eq_zero hx, zero_mul])
    (fun z _ => hF z) hδ
  exact ⟨u, hu.trans (EventuallyEq.of_eq hFe.symm)⟩

/-- `η ∘ σ⁻¹` is locally `H^k` for a stereographic chart `σ`. -/
lemma gwIsoMixL_hol (hη : ∀ y, SobInvHloc k η y) (s : ℝ) (hs : s ^ 2 = 1) (w : ℂ) :
    SobInvAt sobInv_Lℂ k (η ∘ (holChart s hs).symm) w := by
  have hy : (holChart s hs).symm w ∈ (holChart s hs).source :=
    (holChart s hs).map_target (mem_univ w)
  have := (sobInvHloc_iff_hol s hs hy η).1 (hη _)
  rwa [(holChart s hs).right_inv (mem_univ w)] at this

/-- **The neck representatives of a locally `H^k` section which is constant near the nodal point
lie in `H^{k,δ}`**, for stereographic neck charts with `s₀ = 0`. -/
theorem gwIsoMixL_neck (hS : gwIso2_IsStd A) (hη : ∀ y, SobInvHloc k η y) (j : Fin A.nn)
    (hc : ∀ᶠ y in 𝓝 (A.node j), η y = η (A.node j)) (l : Fin (Module.finrank ℝ E)) {δ : ℝ}
    (hδ : 0 ≤ δ) : ∃ u : H k hδ, (H.val u : ℝ × ℝ → ℝ) =ᵐ[cyl] neckRep A j l η := by
  obtain ⟨⟨s, hs, hh⟩, h0⟩ := hS j
  set φ := A.hol j
  have hg : ∀ w : ℂ, SobInvAt sobInv_Lℂ k (η ∘ φ.symm) w := fun w => by
    rw [show φ = holChart s hs from hh]; exact gwIsoMixL_hol hη s hs w
  have hgP : ∀ p, SobInvAt saGL k (fun p => η (φ.symm (expPolar p))) p := fun p =>
    gwIsoIR_sobInvAt_expPolar (hg (expPolar p))
  set q := crd l (η (A.node j))
  set F : ℝ × ℝ → ℝ := fun p => Real.smoothTransition p.1 *
    (crdL l (η (φ.symm (expPolar p))) - q) with hFdef
  have hF : ∀ p, SobInvAt saGL k F p := fun p =>
    (((gwIsoIR_sobInvAt_clm (hgP p) (crdL l)).add (sobInvAt_const saGL (-q) p)).congr
      (Eventually.of_forall fun _ => by simp [sub_eq_add_neg])).smul
      (h := fun p : ℝ × ℝ => Real.smoothTransition p.1)
      (Eventually.of_forall fun _ => (Real.smoothTransition.contDiff.comp contDiff_fst).contDiffAt)
  have hFe : neckRep A j l η = F := by
    funext p
    simp only [neckRep, neckConst, gwIso_tcc, h0, add_zero, hFdef, crdL_apply]
    rfl
  have hc0 : ∀ᶠ w in 𝓝 (0 : ℂ), η (φ.symm w) = η (A.node j) := by
    have hcs : ContinuousAt φ.symm 0 := by
      rw [show φ = holChart s hs from hh]
      exact (holChart s hs).continuousAt_symm (mem_univ 0)
    have e0 : φ.symm 0 = A.node j := gwIso2_hol_symm_zero j
    rw [ContinuousAt, e0] at hcs
    exact hcs.eventually hc
  obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff.1 hc0
  set S₀ := -Real.log r / (2 * Real.pi)
  have hF0 : ∀ x : ℝ × ℝ, x.1 ∉ Icc 0 S₀ → F x = 0 := by
    intro x hx
    rcases lt_or_ge x.1 0 with h | h
    · simp only [hFdef, Real.smoothTransition.zero_of_nonpos h.le, zero_mul]
    have hx1 : S₀ < x.1 := by
      by_contra hcon; exact hx ⟨h, not_lt.1 hcon⟩
    have hn : dist (expPolar x) 0 < r := by
      rw [dist_zero_right, expPolar, Complex.norm_exp]
      have hre : (-2 * (Real.pi : ℂ) * ((x.1 : ℂ) + (x.2 : ℂ) * Complex.I)).re =
          -2 * Real.pi * x.1 := by simp
      rw [hre]
      have hpi := Real.pi_pos
      have : -2 * Real.pi * x.1 < Real.log r := by
        have := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).1 hx1
        linarith
      calc Real.exp (-2 * Real.pi * x.1) < Real.exp (Real.log r) := Real.exp_lt_exp.2 this
        _ = r := Real.exp_log hr
    simp only [hFdef, crdL_apply, hrb hn, q, sub_self, mul_zero]
  have hper : ∀ s t (n : ℤ), F (s, t + n) = F (s, t) := fun s t n => by
    simp only [hFdef, expPolar_add_int]
  obtain ⟨u, hu⟩ := gwIsoIL_good_per hper hF0 hF hδ
  exact ⟨u, hu.trans (EventuallyEq.of_eq hFe.symm)⟩

end Blocks

/-! ## 3. The level-`m` blocks -/

section Level

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0}
  {hmono : StrictMono δ} {η : S2 → E}

/-- The neck block `(j, l)` of the image on level `0` of a level-`m` tuple. -/
lemma gwIsoMixL_neck_toBase (m : ℕ) (b : (blocks A δ h0 hmono) m)
    (jl : Fin A.nn × Fin (Module.finrank ℝ E)) :
    ((blocks A δ h0 hmono).toBase m b).2 jl =
      ((b.2 jl).1, (Neck.scCyl δ h0 hmono).toBase m (b.2 jl).2) := by
  refine (gwIso_neck_toBase m b jl).trans ?_
  refine (ScBanach.prod_toBase (ScBanach.const ℝ) (Neck.scCyl δ h0 hmono) m (b.2 jl)).trans ?_
  exact Prod.ext (ScBanach.const_toBase ℝ m _) rfl

/-- The `L²` class of the neck block `(j, l)` of the image on level `0` of a level-`m` tuple. -/
lemma gwIsoMixL_val_neck_toBase (m : ℕ) (b : (blocks A δ h0 hmono) m)
    (jl : Fin A.nn × Fin (Module.finrank ℝ E)) :
    H.val (((blocks A δ h0 hmono).toBase m b).2 jl).2 = H.val (b.2 jl).2 := by
  rw [gwIsoMixL_neck_toBase]
  exact Neck.val_toBase δ h0 hmono m (b.2 jl).2

/-- **The level-`m` blocks of a locally `H^{3+m}` section constant near `±e₂`**: the disc
representatives and, at each nodal point, the value and the neck representative, in
`H^{3+m,δ_m}`. -/
def gwIsoMixL_blocks (m : ℕ) (hS : gwIso2_IsStd A) (hη : ∀ y, SobInvHloc (3 + m) η y)
    (h2 : ∀ᶠ y in 𝓝 (pt 2), η y = η (pt 2)) (hn : ∀ᶠ y in 𝓝 (-pt 2), η y = η (-pt 2)) :
    (blocks A δ h0 hmono) m :=
  (fun il => (gwIsoMixL_disc (A := A) hη il.1 il.2 (Neck.δ_nonneg δ h0 hmono m)).choose,
    fun jl => (crd jl.2 (η (A.node jl.1)), (gwIsoMixL_neck hS hη jl.1
      (gwIsoIR_const_node h2 hn jl.1) jl.2 (Neck.δ_nonneg δ h0 hmono m)).choose))

/-- **The image on level `0` of the level-`m` blocks represents `η`.** -/
theorem gwIsoMixL_isRep (m : ℕ) (hS : gwIso2_IsStd A) (hη : ∀ y, SobInvHloc (3 + m) η y)
    (h2 : ∀ᶠ y in 𝓝 (pt 2), η y = η (pt 2)) (hn : ∀ᶠ y in 𝓝 (-pt 2), η y = η (-pt 2)) :
    IsRep (A := A) η ((blocks A δ h0 hmono).toBase m (gwIsoMixL_blocks m hS hη h2 hn)) := by
  refine ⟨fun i l => ?_, fun j l => ⟨?_, ?_⟩⟩
  · change (H.val (((blocks A δ h0 hmono).toBase m (gwIsoMixL_blocks m hS hη h2 hn)).1 (i, l))
      : ℝ × ℝ → ℝ) =ᵐ[cyl] _
    rw [val_blocks_toBase]
    exact (gwIsoMixL_disc (A := A) hη i l (Neck.δ_nonneg δ h0 hmono m)).choose_spec
  · change (((blocks A δ h0 hmono).toBase m (gwIsoMixL_blocks m hS hη h2 hn)).2 (j, l)).1 = _
    rw [gwIsoMixL_neck_toBase]
    rfl
  · change (H.val (((blocks A δ h0 hmono).toBase m (gwIsoMixL_blocks m hS hη h2 hn)).2
      (j, l)).2 : ℝ × ℝ → ℝ) =ᵐ[cyl] _
    rw [gwIsoMixL_val_neck_toBase]
    exact (gwIsoMixL_neck hS hη j (gwIsoIR_const_node h2 hn j) l
      (Neck.δ_nonneg δ h0 hmono m)).choose_spec

end Level

/-! ## 4. The regularity of the splicing isomorphism -/

section Reg

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ}
  (ha0 : a ≠ 0) (ha1 : ‖a‖ < gwIsoKP_a1 A hF)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "ha" => gwIsoKP_a1_half hF ha1

/-- `w ∈ H^{3,δ₀}_c` **lies on level `m`**: it is the image of a point of level `m`. -/
def gwIsoMixL_OnLvl (m : ℕ) (w : SE 0) : Prop :=
  ∃ w' : SE m, (sectionSc A δ h0 hmono hD).toBase m w' = w

/-- A point whose blocks are the image of a level-`m` tuple lies on level `m`. -/
lemma gwIsoMixL_onLvl_of_blocks (m : ℕ) (w : SE 0) (b : (blocks A δ h0 hmono) m)
    (hb : (blocks A δ h0 hmono).toBase m b = w.1) : gwIsoMixL_OnLvl hD m w := by
  have hmem : b ∈ (blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) m :=
    (ScBanach.mem_levelSub _).2 (hb ▸ w.2)
  refine ⟨⟨b, hmem⟩, Subtype.ext ?_⟩
  exact ((blocks A δ h0 hmono).ofSubspaceScale_coe_toBase hD.isClosed m ⟨b, hmem⟩).trans hb

include hS hδ0 hβ in
/-- **The regularity of the splicing isomorphism** (§2.4): for `0 < |a| < a₁`, if `w` lies in the
core fibre `K_a = {π_a w = w}` and `⊕_a η_w` is locally `H^{3+m}` at every point of the torus
`S_a`, then `w` lies on level `m` of `H^{3,δ₀}_c`, i.e. its blocks lie in `H^{3+m,δ_m}`. -/
theorem gwIsoMixL_reg (m : ℕ) (w : SE 0) (hw : gwIsoLS_proj S j hβ hF hD a w = w)
    (hreg : ∀ x, SobInvHloc (3 + m)
      (fun y : (gwIsoT_surf ha0 (ha)).S => gwIsoG_u β a (gwIsoU_eta hD w) y) x) :
    gwIsoMixL_OnLvl hD m w := by
  set f : (gwIsoT_surf ha0 (ha)).S → E := fun y => gwIsoG_u β a (gwIsoU_eta hD w) y
  have hf3 : ∀ x, SobInvHloc 3 f x := gwIsoG_sobInvHloc ha0 (ha) hβ (gwIsoG_sec_eta hD hS w)
  have hcore := (gwIsoIC_fib_core S j hD hF hδ0 hβ ha1 w).1 ((gwIsoIC_mem_fib S j hD hF hβ w).2 hw)
  have hvec := gwIsoIC_core S j hD hS hF hβ ha0 ha1 hf3 hδ0
  have heq : gwIsoIC_vec hD hS hF hβ ha0 ha1 hf3 = w :=
    gwIsoLI_eta_inj S hβ hD hS hF hδ0 ha0 hvec hcore
      (funext fun y => gwIsoIC_glued hD hS hF hβ ha0 ha1 hf3 y)
  have hη : gwIsoU_eta hD w = gwIsoIS_eta ha0 (ha) β f := by
    rw [← heq]; exact gwIsoIC_eta_vec hD hS hF hβ ha0 ha1 hf3
  have hηk : ∀ y, SobInvHloc (3 + m) (gwIsoIS_eta ha0 (ha) β f) y := gwIsoMixL_eta hβ hreg
  set b := gwIsoMixL_blocks (A := A) (δ := δ) (h0 := h0) (hmono := hmono) m hS hηk
    (gwIsoIC_nhds_pt2 hF hβ ha0 ha1 (w := f)) (gwIsoIC_nhds_neg hF hβ ha0 ha1 (w := f))
  have hr := gwIsoMixL_isRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono) m hS hηk
    (gwIsoIC_nhds_pt2 hF hβ ha0 ha1 (w := f)) (gwIsoIC_nhds_neg hF hβ ha0 ha1 (w := f))
  have hr' : IsRep (A := A) (gwIsoIS_eta ha0 (ha) β f) w.1 := hη ▸ (gwIsoU_eta_spec hD w).2.2
  exact gwIsoMixL_onLvl_of_blocks hD m w b (gwIso_isRep_unique hr hr')

end Reg

end GWMemoir
