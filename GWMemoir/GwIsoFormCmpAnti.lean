import GWMemoir.GwIsoFormCmpRead

/-!
# The hat anti-gluing of the blocks and of the readings

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the hat gluing
`Φ̂_a = (⊕̂_a, ⊖̂_a)`, Theorem 2.50, pp. 49–52) and §3.1 (the fibre of p. 66), at the self-node of
`sphereNode` along `u ≡ 0`, on an atlas with stereographic neck charts (`gwIso2_IsStd`).

The node pair `P_k v = ([v_{j,k}], [-v_{πj,k}(-s, -t)])` of `GWMemoir.GwIsoFormIns` and the
relation `GwIsoFHGAnti` of `GWMemoir.GwIsoFormHatGlue` describe the same condition `⊖̂_a = 0`:

* `gwIsoCmp_hol`: the neck chart at `e₂` is `χ`, the one at `-e₂` is `σ = χ ∘ R`.
* **`gwIsoCmp_neckRep`**: the neck representative of a form is `β⁺(s) e_k*(F(s, t))`, where `F`
  is the reading of `ξ(∂_s)` (`gwIsoCmp_read`) at `e₂`, and `-(F ∘ R)` at `-e₂`: the polar
  coordinates of `σ` are `(s', t') = (-s, -t)`, and `∂_{s'} = -∂_s`.
* **`gwIsoCmp_val_anti`**: the representative of `⊖̂_{ρ(a)}(P_k v)` is `-e_k*(K)`, with
  `K(ζ) = (1 - b(Re ζ)) F(ζ) - b(Re ζ) F(ζ - λ_a)` (`gwIsoCmp_K`), the cut-off, length and twist
  of `GwIsoFHGAnti`; the neck cut-offs are `1` where `b` and `1 - b` do not vanish.
* **`gwIsoCmp_anti_iff`**: for `v` representing a form whose reading is continuous off `±e₂`,
  `⊖̂_{ρ(a)}(P_k v) = 0` for every `k` if and only if `GwIsoFHGAnti β a (gwIsoCmp_read ξ)`: the
  first is an equality almost everywhere, and `K` is continuous and `1`-periodic in `t`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength glTwist)

local notation "st" => Real.smoothTransition

/-! ## 1. The neck charts and the neck representatives -/

section Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}

lemma gwIsoCmp_pt2_ne : (pt 2 : S2) ≠ -pt 2 := by
  have h := nodeSa_chi_symm_ne 0
  rwa [nodeSa_chi_symm_zero] at h

/-- **The neck charts of a stereographic atlas**: `χ` at `e₂`, `σ` at `-e₂`. -/
lemma gwIsoCmp_hol (hS : gwIso2_IsStd A) (j : Fin A.nn) :
    (A.hol j = nodeU_chart ∧ A.node j = pt 2) ∨ (A.hol j = sig ∧ A.node j = -pt 2) := by
  obtain ⟨⟨s, hs, hh⟩, -⟩ := hS j
  have hsrc := (A.isHol j).1
  have h1 : (s - 1) * (s + 1) = 0 := by ring_nf; linarith
  rcases mul_eq_zero.1 h1 with h | h
  · obtain rfl : s = 1 := by linarith
    right
    refine ⟨hh, ?_⟩
    rcases gwIsoIR_node j with hn | hn
    · rw [hh, hn] at hsrc
      exact absurd rfl ((mem_sig_source_iff _).1 hsrc)
    · exact hn
  · obtain rfl : s = -1 := by linarith
    left
    refine ⟨hh, ?_⟩
    rcases gwIsoIR_node j with hn | hn
    · exact hn
    · rw [hh, hn] at hsrc
      exact absurd rfl ((nodeSa_mem_chi_source_iff _).1 hsrc)

lemma gwIsoCmp_polar_sig (p : ℝ × ℝ) : sphereNode.polar sig p = gwIsoCmp_P (-p) := by
  change sig.symm (expPolar p) = _
  rw [gwIsoG_sig_symm_eq (expPolar_ne_zero p), gwIsoCmp_P_eq, gwIsoCmp_expPolar_neg]

/-- The reading of `-(f ∘ R)`, twice, is `f`. -/
lemma gwIsoCmp_act_act (f : S2 → E) : gwIsoFHG_act (gwIsoFHG_act f) = f := by
  funext y
  simp [gwIsoFHG_act, gwIso_R_R]

/-- **The reading of a form at the nodal point `y`**: `f` at `e₂`, `-(f ∘ R)` at `-e₂`. -/
def gwIsoCmp_Gn (y : S2) (f : S2 → E) : S2 → E :=
  haveI := Classical.dec (y = pt 2)
  if y = pt 2 then f else gwIsoFHG_act f

lemma gwIsoCmp_Gn_pt2 (f : S2 → E) : gwIsoCmp_Gn (pt 2) f = f := by
  simp [gwIsoCmp_Gn]

lemma gwIsoCmp_Gn_neg2 (f : S2 → E) : gwIsoCmp_Gn (-pt 2) f = gwIsoFHG_act f := by
  simp [gwIsoCmp_Gn, gwIsoCmp_pt2_ne.symm]

/-- The reading in the coordinate `(s, t)`: `f(σ(s, t))`. -/
def gwIsoCmp_Fp (f : S2 → E) (x : ℝ × ℝ) : E := f (gwIsoCmp_P x)

lemma gwIsoCmp_Fp_int (f : S2 → E) (s t : ℝ) (n : ℤ) :
    gwIsoCmp_Fp f (s, t + n) = gwIsoCmp_Fp f (s, t) := by
  simp only [gwIsoCmp_Fp, gwIsoCmp_P_add_int]

lemma gwIsoCmp_Fp_act (f : S2 → E) (x : ℝ × ℝ) :
    gwIsoCmp_Fp (gwIsoFHG_act f) x = -gwIsoCmp_Fp f (-x) := by
  simp only [gwIsoCmp_Fp, gwIsoFHG_act, gwIsoCmp_R_P]

lemma gwIsoCmp_neckRep_chi {j : Fin A.nn} (hj : A.hol j = nodeU_chart) (h0 : A.s0 j = 0)
    (k : Fin (Module.finrank ℝ E)) (ξ : Form E sphereNode) (p : ℝ × ℝ) :
    formNeckRep A j k ξ p = st p.1 * crd k (ξ (gwIsoCmp_P p) (gwIsoCmp_D p)) := by
  have hpol : sphereNode.polar (A.hol j) = gwIsoCmp_P := funext fun q =>
    congrArg (fun c => sphereNode.polar c q) hj
  simp only [formNeckRep, NodalSurface.formInPolar, gwIso_tcc, h0, sub_zero]
  erw [hpol]
  rfl

lemma gwIsoCmp_neckRep_sig {j : Fin A.nn} (hj : A.hol j = sig) (h0 : A.s0 j = 0)
    (k : Fin (Module.finrank ℝ E)) (ξ : Form E sphereNode) (p : ℝ × ℝ) :
    formNeckRep A j k ξ p = st p.1 * crd k (-(ξ (gwIsoCmp_P (-p)) (gwIsoCmp_D (-p)))) := by
  have hpol : sphereNode.polar (A.hol j) = gwIsoCmp_P ∘ Neg.neg := funext fun q =>
    (congrArg (fun c => sphereNode.polar c q) hj).trans (gwIsoCmp_polar_sig q)
  have hn : HasFDerivAt (fun q : ℝ × ℝ => -q) (-ContinuousLinearMap.id ℝ (ℝ × ℝ)) p :=
    (hasFDerivAt_id p).neg
  have h2 := mfderiv_comp p (gwIsoCmp_mdiff_P (-p)) hn.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, hn.fderiv] at h2
  simp only [formNeckRep, NodalSurface.formInPolar, gwIso_tcc, h0, sub_zero]
  erw [hpol, h2]
  congr 2
  change ξ (gwIsoCmp_P (-p)) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) gwIsoCmp_P (-p)
    (-((1, 0) : ℝ × ℝ))) = _
  refine (congrArg (ξ (gwIsoCmp_P (-p)))
    ((mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) gwIsoCmp_P (-p)).map_neg _)).trans ?_
  exact (ξ (gwIsoCmp_P (-p))).map_neg _

/-- **The neck representatives in the reading**: `β⁺(s) e_k*(F(s, t))`, `F` the reading of `ξ`
at the nodal point of the neck. -/
theorem gwIsoCmp_neckRep (hS : gwIso2_IsStd A) (j : Fin A.nn) (k : Fin (Module.finrank ℝ E))
    (ξ : Form E sphereNode) (p : ℝ × ℝ) :
    formNeckRep A j k ξ p =
      st p.1 * crd k (gwIsoCmp_Fp (gwIsoCmp_Gn (A.node j) (gwIsoCmp_read ξ)) p) := by
  have h0 : A.s0 j = 0 := (hS j).2
  rcases gwIsoCmp_hol hS j with ⟨hh, hn⟩ | ⟨hh, hn⟩
  · rw [gwIsoCmp_neckRep_chi hh h0, hn, gwIsoCmp_Gn_pt2, gwIsoCmp_Fp, gwIsoCmp_read_P]
  · rw [gwIsoCmp_neckRep_sig hh h0, hn, gwIsoCmp_Gn_neg2, gwIsoCmp_Fp_act, gwIsoCmp_Fp,
      gwIsoCmp_read_P]

/-- At the other nodal point the reading is `-(G ∘ R)`. -/
lemma gwIsoCmp_Gn_R (j : Fin A.nn) (S : gwIso_Sym A) (f : S2 → E) :
    gwIsoCmp_Gn (A.node (S.πn j)) f = gwIsoFHG_act (gwIsoCmp_Gn (A.node j) f) := by
  rw [S.node_π]
  rcases gwIsoIR_node j with hn | hn <;> rw [hn]
  · rw [gwIso_R_pt2, gwIsoCmp_Gn_neg2, gwIsoCmp_Gn_pt2]
  · rw [gwIso_R_neg_pt2, gwIsoCmp_Gn_pt2, gwIsoCmp_Gn_neg2, gwIsoCmp_act_act]

end Neck

/-! ## 2. The function `K` and the relation `⊖̂_a = 0` -/

section K

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (β : ℝ → ℝ) (a : ℂ)

/-- **`K(ζ) = (1 - b(Re ζ)) F(ζ) - b(Re ζ) F(ζ - λ_a)`** in the coordinate `(s, t)`. -/
def gwIsoCmp_K (G : S2 → E) (x : ℝ × ℝ) : E :=
  (1 - gwIsoIS_b β (glLength a) x.1) • gwIsoCmp_Fp G x -
    gwIsoIS_b β (glLength a) x.1 •
      gwIsoCmp_Fp G (x.1 - (gwIsoG_lam a).re, x.2 - (gwIsoG_lam a).im)

variable {β a}

lemma gwIsoCmp_F_Fp (G : S2 → E) (ζ : ℂ) : gwIsoFHG_F G ζ = gwIsoCmp_Fp G (ζ.re, ζ.im) :=
  gwIsoCmp_F_eq G ζ

/-- **`⊖̂_a f = 0` is `K = 0`.** -/
lemma gwIsoCmp_anti_iff_K (G : S2 → E) :
    GwIsoFHGAnti β a G ↔ ∀ x, gwIsoCmp_K β a G x = 0 := by
  constructor
  · intro h x
    have e := h ⟨x.1, x.2⟩
    rw [gwIsoCmp_F_Fp, gwIsoCmp_F_Fp] at e
    simp only [Complex.sub_re, Complex.sub_im] at e
    rw [gwIsoCmp_K, e, sub_self]
  · intro h ζ
    have e := h (ζ.re, ζ.im)
    rw [gwIsoCmp_F_Fp, gwIsoCmp_F_Fp]
    simp only [Complex.sub_re, Complex.sub_im]
    exact sub_eq_zero.1 e

lemma gwIsoCmp_K_int (G : S2 → E) (s t : ℝ) (n : ℤ) :
    gwIsoCmp_K β a G (s, t + n) = gwIsoCmp_K β a G (s, t) := by
  simp only [gwIsoCmp_K]
  rw [gwIsoCmp_Fp_int, show t + n - (gwIsoG_lam a).im = t - (gwIsoG_lam a).im + n by ring,
    gwIsoCmp_Fp_int]

lemma gwIsoCmp_continuous_Fp {G : S2 → E} (hc : ∀ y, ¬ gwIsoCmp_nd y → ContinuousAt G y) :
    Continuous (gwIsoCmp_Fp G) :=
  continuous_iff_continuousAt.2 fun x =>
    (hc _ (gwIsoCmp_P_not_nd x)).comp gwIsoCmp_continuous_P.continuousAt

lemma gwIsoCmp_continuous_K (hβ : IsCutoff β) {G : S2 → E}
    (hc : ∀ y, ¬ gwIsoCmp_nd y → ContinuousAt G y) : Continuous (gwIsoCmp_K β a G) := by
  have hb : Continuous fun x : ℝ × ℝ => gwIsoIS_b β (glLength a) x.1 :=
    hβ.smooth.continuous.comp ((continuous_fst.sub continuous_const).sub continuous_const)
  have hF := gwIsoCmp_continuous_Fp hc
  exact ((continuous_const.sub hb).smul hF).sub (hb.smul (hF.comp
    ((continuous_fst.sub continuous_const).prodMk (continuous_snd.sub continuous_const))))

lemma gwIsoCmp_eq_of_crd {e e' : E} (h : ∀ k : Fin (Module.finrank ℝ E), crd k e = crd k e') :
    e = e' :=
  (Module.finBasis ℝ E).ext_elem fun k => by simpa [Module.Basis.coord_apply] using h k

/-- **`K = 0` almost everywhere on the cylinder implies `K = 0`**, for a reading continuous
off `±e₂`. -/
theorem gwIsoCmp_K_zero_of_ae (hβ : IsCutoff β) {G : S2 → E}
    (hc : ∀ y, ¬ gwIsoCmp_nd y → ContinuousAt G y) (h : ∀ᵐ x ∂cyl, gwIsoCmp_K β a G x = 0)
    (x : ℝ × ℝ) : gwIsoCmp_K β a G x = 0 := by
  have hK := gwIsoCmp_continuous_K (a := a) hβ hc
  have hin : ∀ s t, 0 < t → t < 1 → gwIsoCmp_K β a G (s, t) = 0 := by
    intro s t h1 h2
    refine gwIsoCmp_eq_of_crd fun k => ?_
    rw [map_zero]
    have hck : Continuous fun x => crd k (gwIsoCmp_K β a G x) :=
      (crd k).continuous_of_finiteDimensional.comp hK
    have hae : (fun x => crd k (gwIsoCmp_K β a G x)) =ᵐ[cyl] 0 := by
      filter_upwards [h] with x hx
      rw [hx, map_zero]; rfl
    exact eq_zero_of_ae_of_continuousAt (p₀ := (s, t)) h1 h2 hck.continuousAt hae
  obtain ⟨s, t⟩ := x
  have hcl : ∀ t' ∈ Icc (0 : ℝ) 1, gwIsoCmp_K β a G (s, t') = 0 := by
    have hF : Continuous fun t' : ℝ => gwIsoCmp_K β a G (s, t') :=
      hK.comp (continuous_const.prodMk continuous_id)
    have := closure_minimal (s := Ioo (0 : ℝ) 1) (fun t' ht' => hin s t' ht'.1 ht'.2)
      (isClosed_eq hF continuous_const)
    rwa [closure_Ioo zero_ne_one] at this
  have e := gwIsoCmp_K_int (β := β) (a := a) G s (Int.fract t) ⌊t⌋
  rw [Int.fract_add_floor] at e
  rw [e]
  exact hcl _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩

end K

/-! ## 3. The representative of `⊖̂_{ρ(a)}(P_k v)` -/

section Block

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))} (S : gwIso_Sym A)
  (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

lemma gwIsoCmp_val_shH {m : ℕ} {d : ℝ} {hd : 0 ≤ d} {u : H m hd} {g : ℝ × ℝ → ℝ}
    (hu : (H.val u : ℝ × ℝ → ℝ) =ᵐ[cyl] g)
    (R ϑ : ℝ) : (H.val (Neck.shH R ϑ u) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => g (Neck.shT R ϑ x) :=
  (Neck.val_shH R ϑ u).trans
    ((Neck.measurePreserving_shT R ϑ).quasiMeasurePreserving.ae_eq_comp hu)

lemma gwIsoCmp_val_reflH {m : ℕ} {d : ℝ} {hd : 0 ≤ d} {u : H m hd} {g : ℝ × ℝ → ℝ}
    (hu : (H.val u : ℝ × ℝ → ℝ) =ᵐ[cyl] g) :
    (H.val (Neck.reflH 0 0 u) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => g (Neck.rfT 0 0 x) :=
  (Neck.val_reflH 0 0 u).trans
    ((Neck.measurePreserving_rfT 0 0).quasiMeasurePreserving.ae_eq_comp hu)

lemma gwIsoCmp_val_neg {m : ℕ} {d : ℝ} {hd : 0 ≤ d} {u : H m hd} {g : ℝ × ℝ → ℝ}
    (hu : (H.val u : ℝ × ℝ → ℝ) =ᵐ[cyl] g) :
    (H.val (-u) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => -g x := by
  have h1 : (H.val (-u) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => (-1 : ℝ) • H.val u x := by
    rw [show -u = (-1 : ℝ) • u by simp]
    exact val_smul_ae (-1) u
  filter_upwards [h1, hu] with x h1 h2
  rw [h1, h2]; simp

lemma gwIsoCmp_val_mulHL {m : ℕ} {d : ℝ} {hd : 0 ≤ d} {χ : ℝ → ℝ} (hχ : Mult m χ)
    {u : H m hd}
    {g : ℝ × ℝ → ℝ} (hu : (H.val u : ℝ × ℝ → ℝ) =ᵐ[cyl] g) :
    (H.val (Neck.mulHL χ hχ u) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => χ x.1 * g x := by
  filter_upwards [Neck.val_mulHL χ hχ u, hu] with x h1 h2
  rw [← h2]
  exact h1

/-- The neck cut-off `β⁺` is `1` where `β_a - 1` does not vanish. -/
lemma gwIsoCmp_st_one {β : ℝ → ℝ} (hβ : IsCutoff β) {R : ℝ} (hR : 4 ≤ R) (s : ℝ) :
    (Neck.βa β R s - 1) * st s = Neck.βa β R s - 1 := by
  rcases le_or_gt s (R / 2 - 1) with h | h
  · rw [Neck.βa_one hβ h]; ring
  · rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]

lemma gwIsoCmp_st_one' {β : ℝ → ℝ} (hβ : IsCutoff β) {R : ℝ} (hR : 4 ≤ R) (s : ℝ) :
    Neck.βa β R s * st (-(s - R)) = Neck.βa β R s := by
  rcases le_or_gt (R / 2 + 1) s with h | h
  · rw [Neck.βa_zero hβ h]; ring
  · rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)
  (hb : gwIsoLen_rho a ≠ 0) (hb2 : ‖gwIsoLen_rho a‖ < 1 / 2)

include hβ ha0 ha in
/-- **The representative of `⊖̂_{ρ(a)}(P_k v)` is `-e_k*(K)`**, `K` built from the reading of
`ξ` at the nodal point of the neck `j`. -/
theorem gwIsoCmp_val_anti (hS : gwIso2_IsStd A) (k : Fin (Module.finrank ℝ E))
    {ξ : Form E sphereNode} {v : (fibreBlocks A δ h0 hmono) 0} (hr : IsFormRep ξ v) :
    (H.val (Neck.PhiHat 2 δ h0 hmono hβ (Neck.two_le_glLength hb hb2)
      (glTwist (gwIsoLen_rho a)) 0 (gwIsoFI_pair S j δ h0 hmono 0 k v)).2 : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => -crd k (gwIsoCmp_K β a (gwIsoCmp_Gn (A.node j) (gwIsoCmp_read ξ)) x) := by
  set G := gwIsoCmp_Gn (A.node j) (gwIsoCmp_read ξ) with hG
  set R := glLength (gwIsoLen_rho a) with hRdef
  set ϑ := glTwist (gwIsoLen_rho a) with hϑ
  have hR : R = glLength a + 2 := gwIsoLen_glLength ha0
  have hR4 : 4 ≤ R := by rw [hR]; linarith [Neck.four_lt_glLength ha0 ha]
  have hlr : (gwIsoG_lam a).re = R := by rw [gwIsoG_lam_re ha0 ha, hR]
  have hli : (gwIsoG_lam a).im = ϑ := by
    rw [hϑ, gwIsoLen_glTwist]; rfl
  have hbR : ∀ s, gwIsoIS_b β (glLength a) s = Neck.βa β R s := fun s => by
    simp only [gwIsoIS_b, Neck.βa, hR]; congr 1; ring
  -- the two neck blocks
  have hvj : (H.val (v.2 (j, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => st x.1 * crd k (gwIsoCmp_Fp G x) :=
    (hr.2 j k).trans (Eventually.of_forall fun x => gwIsoCmp_neckRep hS j k ξ x)
  have hvπ : (H.val (v.2 (S.πn j, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => st x.1 * crd k (gwIsoCmp_Fp (gwIsoFHG_act G) x) :=
    (hr.2 (S.πn j) k).trans (Eventually.of_forall fun x => by
      rw [gwIsoCmp_neckRep hS (S.πn j) k ξ x, gwIsoCmp_Gn_R j S])
  have hw := gwIsoCmp_val_neg (gwIsoCmp_val_reflH hvπ)
  have hsh := gwIsoCmp_val_shH hw R ϑ
  have h5 := gwIsoCmp_val_mulHL (Neck.m5 hβ R (2 + 0)) hvj
  have h1 := gwIsoCmp_val_mulHL (Neck.m1 hβ R (2 + 0)) hsh
  have e : (Neck.PhiHat 2 δ h0 hmono hβ (Neck.two_le_glLength hb hb2) ϑ 0
      (gwIsoFI_pair S j δ h0 hmono 0 k v)).2 =
      Neck.mulHL _ (Neck.m5 hβ R (2 + 0)) (v.2 (j, k)) +
        Neck.mulHL _ (Neck.m1 hβ R (2 + 0))
          (Neck.shH R ϑ (-Neck.reflH 0 0 (v.2 (S.πn j, k)))) := by
    rw [gwIsoFI_pair_apply, Neck.phiHat_apply]
    rfl
  rw [e]
  filter_upwards [val_add_ae _ _, h5, h1] with x hx hx5 hx1
  rw [hx, hx5, hx1]
  -- the pointwise identity
  obtain ⟨n₁, hn₁⟩ := Neck.rot_int ϑ x.2
  obtain ⟨n₂, hn₂⟩ := Neck.rot_int (Neck.rot ϑ x.2) 0
  have ey : Neck.rfT 0 0 (Neck.shT R ϑ x) = (-(x.1 - R), Neck.rot (Neck.rot ϑ x.2) 0) := by
    simp only [Neck.rfT, Neck.shT, zero_sub]
  have ep : -((-(x.1 - R), Neck.rot (Neck.rot ϑ x.2) 0) : ℝ × ℝ) =
      (x.1 - R, (x.2 - ϑ) + ((n₁ - n₂ : ℤ) : ℝ)) := by
    rw [hn₂, hn₁]
    ext <;> simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_sub] <;> ring
  rw [ey, gwIsoCmp_Fp_act, ep, gwIsoCmp_Fp_int]
  simp only [gwIsoCmp_K, hbR, hlr, hli, map_sub, map_smul, smul_eq_mul, map_neg]
  have q1 := gwIsoCmp_st_one hβ hR4 x.1
  have q2 := gwIsoCmp_st_one' hβ hR4 x.1
  linear_combination crd k (gwIsoCmp_Fp G x) * q1 +
    crd k (gwIsoCmp_Fp G (x.1 - R, x.2 - ϑ)) * q2

include hβ ha0 ha in
/-- **The block `⊖̂` and `GwIsoFHGAnti`**: for `v` representing a form `ξ` whose reading on
`∂_s` is continuous off `±e₂`, the hat anti-gluing parts `⊖̂_{ρ(a)}(P_k v)` all vanish if and
only if the reading of `ξ` satisfies `⊖̂_a = 0` in the sense of `GwIsoFHGAnti`. -/
theorem gwIsoCmp_anti_iff (hS : gwIso2_IsStd A) {ξ : Form E sphereNode}
    {v : (fibreBlocks A δ h0 hmono) 0} (hr : IsFormRep ξ v)
    (hc : ∀ y, ¬ gwIsoCmp_nd y → ContinuousAt (gwIsoCmp_read ξ) y) :
    (∀ k, (Neck.PhiHat 2 δ h0 hmono hβ (Neck.two_le_glLength hb hb2)
      (glTwist (gwIsoLen_rho a)) 0 (gwIsoFI_pair S j δ h0 hmono 0 k v)).2 = 0) ↔
      GwIsoFHGAnti β a (gwIsoCmp_read ξ) := by
  set G := gwIsoCmp_Gn (A.node j) (gwIsoCmp_read ξ) with hG
  have hcG : ∀ y, ¬ gwIsoCmp_nd y → ContinuousAt G y := by
    rcases gwIsoIR_node j with hn | hn
    · rw [hG, hn, gwIsoCmp_Gn_pt2]; exact hc
    · rw [hG, hn, gwIsoCmp_Gn_neg2]
      intro y hy
      have hRy : ¬ gwIsoCmp_nd (gwIso_R y) := fun h => hy (gwIsoCmp_R_nd.1 h)
      exact ((hc _ hRy).comp gwIso_R.continuous.continuousAt).neg
  have hAG : GwIsoFHGAnti β a G ↔ GwIsoFHGAnti β a (gwIsoCmp_read ξ) := by
    rcases gwIsoIR_node j with hn | hn
    · rw [hG, hn, gwIsoCmp_Gn_pt2]
    · rw [hG, hn, gwIsoCmp_Gn_neg2]
      refine ⟨fun h => ?_, gwIsoFHG_anti_act hβ ha0 ha⟩
      have := gwIsoFHG_anti_act hβ ha0 ha h
      rwa [gwIsoCmp_act_act] at this
  rw [← hAG, gwIsoCmp_anti_iff_K]
  constructor
  · intro h
    have hae : ∀ᵐ x ∂cyl, ∀ k, -crd k (gwIsoCmp_K β a G x) = 0 := by
      refine ae_all_iff.2 fun k => ?_
      have h1 := gwIsoCmp_val_anti S j hβ ha0 ha hb hb2 hS k hr
      rw [h k] at h1
      filter_upwards [h1.symm.trans val_zero_ae] with x hx
      exact hx
    have hK : ∀ᵐ x ∂cyl, gwIsoCmp_K β a G x = 0 := by
      filter_upwards [hae] with x hx
      exact gwIsoCmp_eq_of_crd fun k => by rw [map_zero]; exact neg_eq_zero.1 (hx k)
    exact gwIsoCmp_K_zero_of_ae hβ hcG hK
  · intro h k
    refine H_ext_ae ((gwIsoCmp_val_anti S j hβ ha0 ha hb hb2 hS k hr).trans ?_)
    have hz : (fun x => -crd k (gwIsoCmp_K β a G x)) = 0 :=
      funext fun x => by simp [h x]
    rw [hz]
    exact val_zero_ae.symm

end Block

end GWMemoir
