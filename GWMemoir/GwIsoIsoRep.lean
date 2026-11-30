import GWMemoir.GwIsoIsoSec

/-!
# Locally `H³` sections of `S²`, constant near the nodal points, lie in `H^{3,δ₀}_c`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, the space
`H^{3,δ₀}_c(S, u*TQ)` of p. 66, for the sphere with the nodal pair `{e₂, -e₂}` (`sphereNode`) and
`u ≡ 0`, on an atlas with stereographic neck charts (`gwIso2_IsStd`).

A section `η : S² → E` which is locally `H³` at every point of `S²` (`SobInvHloc`) and constant
near `e₂` and near `-e₂` has local representatives in every block, of every weight:

* `gwIsoIR_disc`: the disc representatives `β · e_k*(η ∘ discPt)` lie in `H^{3,δ}`
  (`gwIsoIL_good`, the disc chart read through the chart of `S²` at its centre);
* `gwIsoIR_neck`: the neck representatives `β(s) e_k*(η(σ⁻¹(e^{-2π(s+it)})) - η(x_j))` lie in
  `H^{3,δ}` (`gwIsoIL_good_per`: they vanish for `s ≤ 0` and for large `s`);
* **`gwIsoIR_isRep`**, **`gwIsoIR_mem`**: the tuple `v` of these blocks represents `η`, and
  lies in `sectionsSub` when the values at `±e₂` agree.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Two facts on the class `SobInvAt` -/

section Class

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- `SobInvAt` is preserved by continuous linear maps of the target. -/
lemma gwIsoIR_sobInvAt_clm {L : (ℝ × ℝ) ≃L[ℝ] V} {g : V → E} {w : V} (hg : SobInvAt L k g w)
    (ℓ : E →L[ℝ] F) : SobInvAt L k (fun v => ℓ (g v)) w :=
  ⟨ℓ.continuous.continuousAt.comp hg.1, hg.2.mono fun _ hε ℓ' => hε (ℓ'.comp ℓ)⟩

/-- Near `p₀`, the branch `saGLog p₀` of the logarithm inverts `e^{-2π(s+it)}`. -/
lemma gwIsoIR_saGLog_near (p₀ : ℝ × ℝ) : ∀ᶠ p in 𝓝 p₀, saGLog p₀ (expPolar p) = p := by
  have hU : ∀ᶠ p : ℝ × ℝ in 𝓝 p₀, |p.2 - p₀.2| < 1 / 2 := by
    have hc : Continuous fun p : ℝ × ℝ => |p.2 - p₀.2| :=
      (continuous_snd.sub continuous_const).abs
    exact hc.continuousAt.eventually (p := fun x => x < 1 / 2)
      ((isOpen_lt continuous_id continuous_const).mem_nhds (by simp))
  filter_upwards [hU] with p hp
  set z : ℂ := -2 * Real.pi * (((p.1 - p₀.1 : ℝ) : ℂ) + ((p.2 - p₀.2 : ℝ) : ℂ) * Complex.I)
  have hq : expPolar p / expPolar p₀ = Complex.exp z := by
    rw [expPolar, expPolar, ← Complex.exp_sub]
    congr 1
    simp only [z]; push_cast; ring
  have hzi : z.im = -2 * Real.pi * (p.2 - p₀.2) := by
    simp only [z, Complex.mul_im, Complex.add_im, Complex.ofReal_im, Complex.mul_re,
      Complex.add_re, Complex.ofReal_re, Complex.I_re, Complex.I_im]
    norm_num
  have h1 := abs_lt.1 hp
  have hpi := Real.pi_pos
  have hlog : Complex.log (Complex.exp z) = z :=
    Complex.log_exp (by rw [hzi]; nlinarith) (by rw [hzi]; nlinarith)
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have e : -z / (2 * Real.pi) = ((p.1 - p₀.1 : ℝ) : ℂ) + ((p.2 - p₀.2 : ℝ) : ℂ) * Complex.I := by
    simp only [z]; field_simp
  rw [saGLog, hq, hlog, e]
  ext <;> simp

/-- **The class of `F` at `e^{-2π(s₀+it₀)}` gives the class of `F ∘ e^{-2π(s+it)}` at `p₀`.** -/
theorem gwIsoIR_sobInvAt_expPolar {g : ℂ → E} {p₀ : ℝ × ℝ}
    (h : SobInvAt sobInv_Lℂ k g (expPolar p₀)) : SobInvAt saGL k (g ∘ expPolar) p₀ := by
  have hU : ∀ᶠ p in 𝓝 p₀, expPolar p / expPolar p₀ ∈ Complex.slitPlane := by
    have hc : ContinuousAt (fun p => expPolar p / expPolar p₀) p₀ :=
      (continuous_expPolar.div_const _).continuousAt
    refine hc.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds ?_)
    simp [div_self (expPolar_ne_zero p₀)]
  have hcd : ContDiff ℝ ∞ expPolar := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1 : ℂ) :=
      Complex.ofRealCLM.contDiff.comp contDiff_fst
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.2 : ℂ) :=
      Complex.ofRealCLM.contDiff.comp contDiff_snd
    exact Complex.contDiff_exp.comp (contDiff_const.mul (h1.add (h2.mul contDiff_const)))
  exact h.comp (ψ := expPolar) (φ := saGLog p₀) rfl
    ((hU.and (gwIsoIR_saGLog_near p₀)).mono fun p hp =>
      ⟨hcd.contDiffAt, hp.2, (contDiffAt_saGLog p₀ hp.1).differentiableAt (by simp)⟩)

end Class

/-! ## 2. The blocks -/

section Blocks

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))} {η : S2 → E}

/-- **The disc representatives of a locally `H³` section lie in `H^{3,δ}`.** -/
theorem gwIsoIR_disc (hη : ∀ y, SobInvHloc 3 η y) (i : Fin A.nd)
    (k : Fin (Module.finrank ℝ E)) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ u : H 3 hδ, (H.val u : ℝ × ℝ → ℝ) =ᵐ[cyl] discRep A i k η := by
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
  have hG : ∀ p, SobInvAt saGL 3 (fun p => η (e.symm (sobInv_pl sobInv_LE2 z ε p))) p := by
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
    crdL k (η (e.symm (sobInv_pl sobInv_LE2 z ε p))) with hFdef
  have hF : ∀ p, SobInvAt saGL 3 F p := fun p =>
    (gwIsoIR_sobInvAt_clm (hG p) (crdL k)).smul (h := discCut)
      (Eventually.of_forall fun _ => contDiff_discCut.contDiffAt)
  have hFe : discRep A i k η = F := by
    funext p
    simp only [discRep, gwIso_tcc, hFdef, crdL_apply, NodalSurface.discPt, sobInv_place_eq]
    rfl
  obtain ⟨u, hu⟩ := gwIsoIL_good (k := 3) isCompact_closedDisc closedDisc_sub
    (fun x hx => by rw [hFdef]; simp only [discCut_eq_zero hx, zero_mul])
    (fun z _ => hF z) hδ
  exact ⟨u, hu.trans (EventuallyEq.of_eq hFe.symm)⟩

/-- A neck chart is a stereographic chart whose inverse is locally `H³`-compatible:
`η ∘ σ⁻¹` is of class `SobInvAt` at every point of `ℂ`. -/
lemma gwIsoIR_hol (hη : ∀ y, SobInvHloc 3 η y) (s : ℝ) (hs : s ^ 2 = 1) (w : ℂ) :
    SobInvAt sobInv_Lℂ 3 (η ∘ (holChart s hs).symm) w := by
  have hy : (holChart s hs).symm w ∈ (holChart s hs).source :=
    (holChart s hs).map_target (mem_univ w)
  have := (sobInvHloc_iff_hol s hs hy η).1 (hη _)
  rwa [(holChart s hs).right_inv (mem_univ w)] at this

/-- **The neck representatives of a locally `H³` section which is constant near the nodal point
lie in `H^{3,δ}`**, for stereographic neck charts with `s₀ = 0`. -/
theorem gwIsoIR_neck (hS : gwIso2_IsStd A) (hη : ∀ y, SobInvHloc 3 η y) (j : Fin A.nn)
    (hc : ∀ᶠ y in 𝓝 (A.node j), η y = η (A.node j)) (k : Fin (Module.finrank ℝ E)) {δ : ℝ}
    (hδ : 0 ≤ δ) : ∃ u : H 3 hδ, (H.val u : ℝ × ℝ → ℝ) =ᵐ[cyl] neckRep A j k η := by
  obtain ⟨⟨s, hs, hh⟩, h0⟩ := hS j
  set φ := A.hol j
  have hg : ∀ w : ℂ, SobInvAt sobInv_Lℂ 3 (η ∘ φ.symm) w := fun w => by
    rw [show φ = holChart s hs from hh]; exact gwIsoIR_hol hη s hs w
  have hgP : ∀ p, SobInvAt saGL 3 (fun p => η (φ.symm (expPolar p))) p := fun p =>
    gwIsoIR_sobInvAt_expPolar (hg (expPolar p))
  set q := crd k (η (A.node j))
  set F : ℝ × ℝ → ℝ := fun p => Real.smoothTransition p.1 *
    (crdL k (η (φ.symm (expPolar p))) - q) with hFdef
  have hF : ∀ p, SobInvAt saGL 3 F p := fun p =>
    (((gwIsoIR_sobInvAt_clm (hgP p) (crdL k)).add (sobInvAt_const saGL (-q) p)).congr
      (Eventually.of_forall fun _ => by simp [sub_eq_add_neg])).smul
      (h := fun p : ℝ × ℝ => Real.smoothTransition p.1)
      (Eventually.of_forall fun _ => (Real.smoothTransition.contDiff.comp contDiff_fst).contDiffAt)
  have hFe : neckRep A j k η = F := by
    funext p
    simp only [neckRep, neckConst, gwIso_tcc, h0, add_zero, hFdef, crdL_apply]
    rfl
  -- `η ∘ σ⁻¹` is constant near `0`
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

/-! ## 3. The representative -/

section Rep

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))} (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) {η : S2 → E}

/-- The nodal points of the atlas are `e₂` and `-e₂`. -/
lemma gwIsoIR_node (j : Fin A.nn) : A.node j = pt 2 ∨ A.node j = -pt 2 := by
  obtain ⟨q, hq, hx⟩ := A.node_nodal j
  rw [show q = s(pt 2, -pt 2) from hq] at hx
  exact Sym2.mem_iff.1 hx

lemma gwIsoIR_const_node (h2 : ∀ᶠ y in 𝓝 (pt 2), η y = η (pt 2))
    (hn : ∀ᶠ y in 𝓝 (-pt 2), η y = η (-pt 2)) (j : Fin A.nn) :
    ∀ᶠ y in 𝓝 (A.node j), η y = η (A.node j) := by
  rcases gwIsoIR_node j with h | h <;> rw [h]
  · exact h2
  · exact hn

variable {δ h0 hmono}

/-- **The blocks of `η`**: the disc representatives, and at each nodal point the value and the
neck representative. -/
def gwIsoIR_blocks (hS : gwIso2_IsStd A) (hη : ∀ y, SobInvHloc 3 η y)
    (h2 : ∀ᶠ y in 𝓝 (pt 2), η y = η (pt 2)) (hn : ∀ᶠ y in 𝓝 (-pt 2), η y = η (-pt 2)) :
    (blocks A δ h0 hmono) 0 :=
  (fun ik => (gwIsoIR_disc (A := A) hη ik.1 ik.2 (Neck.δ_nonneg δ h0 hmono 0)).choose,
    fun jk => (crd jk.2 (η (A.node jk.1)), (gwIsoIR_neck hS hη jk.1
      (gwIsoIR_const_node h2 hn jk.1) jk.2 (Neck.δ_nonneg δ h0 hmono 0)).choose))

/-- **The blocks represent `η`.** -/
theorem gwIsoIR_isRep (hS : gwIso2_IsStd A) (hη : ∀ y, SobInvHloc 3 η y)
    (h2 : ∀ᶠ y in 𝓝 (pt 2), η y = η (pt 2)) (hn : ∀ᶠ y in 𝓝 (-pt 2), η y = η (-pt 2)) :
    IsRep (A := A) η (gwIsoIR_blocks (δ := δ) (h0 := h0) (hmono := hmono) hS hη h2 hn) :=
  ⟨fun i k => (gwIsoIR_disc (A := A) hη i k (Neck.δ_nonneg δ h0 hmono 0)).choose_spec,
    fun j k => ⟨rfl, (gwIsoIR_neck hS hη j (gwIsoIR_const_node h2 hn j) k
      (Neck.δ_nonneg δ h0 hmono 0)).choose_spec⟩⟩

lemma gwIsoIR_isContSection (hη : ∀ y, SobInvHloc 3 η y) :
    IsContSection (fun _ : sphereNode.S => (0 : E)) η := fun x => by
  simp only [gwIso_tcc]
  exact (hη x).continuousAt

/-- **A locally `H³` section, constant near `±e₂` with the same value there, has its
representative in `sectionsSub`.** -/
theorem gwIsoIR_mem (hS : gwIso2_IsStd A) (hη : ∀ y, SobInvHloc 3 η y)
    (h2 : ∀ᶠ y in 𝓝 (pt 2), η y = η (pt 2)) (hn : ∀ᶠ y in 𝓝 (-pt 2), η y = η (-pt 2))
    (hm : η (pt 2) = η (-pt 2)) :
    gwIsoIR_blocks (δ := δ) (h0 := h0) (hmono := hmono) hS hη h2 hn ∈ sectionsSub A δ h0 hmono :=
  ⟨η, gwIsoIR_isContSection hη, gwIso2_isMatching hm, gwIsoIR_isRep hS hη h2 hn⟩

end Rep

end GWMemoir
